#![forbid(unsafe_code)]
#![deny(clippy::unwrap_used)]

use std::collections::BTreeMap;
use std::num::NonZeroU64;

/// Vulkan resource tiling class mirrored from `AllocationType::{Linear, NonLinear}` in
/// `Traverse-Research/gpu-allocator` (`src/allocator/mod.rs`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResourceTiling {
    /// Linear buffer or linear image (`VK_IMAGE_TILING_LINEAR`).
    Linear,
    /// Non-linear optimal-tiled image (`VK_IMAGE_TILING_OPTIMAL`).
    Optimal,
}

impl ResourceTiling {
    #[must_use]
    pub const fn conflicts_with(self, other: Self) -> bool {
        !matches!(
            (self, other),
            (Self::Linear, Self::Linear) | (Self::Optimal, Self::Optimal)
        )
    }
}

/// Typed allocation and deallocation errors.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AllocError {
    ZeroSize,
    InvalidAlignment,
    InvalidGranularity,
    ArithmeticOverflow,
    OutOfMemory,
    InvalidHandle,
    DoubleFree,
}

/// Live allocation record returned to callers and verified against all invariants.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Allocation {
    pub handle: NonZeroU64,
    pub offset: u64,
    pub size: u64,
    pub alignment: u64,
    pub tiling: ResourceTiling,
}

/// Free byte range `[offset, offset + size)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FreeBlock {
    pub offset: u64,
    pub size: u64,
}

impl FreeBlock {
    #[must_use]
    pub fn end_addr(self) -> Option<u64> {
        self.offset.checked_add(self.size)
    }
}

/// Checked power-of-two alignment rounding up, matching `GpuSuballocVerify.alignUp` without
/// `u64` wraparound.
pub fn checked_align_up(addr: u64, align: u64) -> Result<u64, AllocError> {
    if align == 0 || !align.is_power_of_two() {
        return Err(AllocError::InvalidAlignment);
    }
    let mask = align - 1;
    let bumped = addr
        .checked_add(mask)
        .ok_or(AllocError::ArithmeticOverflow)?;
    Ok(bumped & !mask)
}

/// Checked granularity page index `addr / granularity`.
#[must_use]
pub const fn page_index(addr: u64, granularity: u64) -> u64 {
    addr / granularity
}

/// Mirrors `is_on_same_page` in `Traverse-Research/gpu-allocator`
/// (`src/allocator/free_list_allocator/mod.rs:58-65`) using checked arithmetic.
pub fn is_on_same_page(
    offset_a: u64,
    size_a: u64,
    offset_b: u64,
    granularity: u64,
) -> Result<bool, AllocError> {
    if size_a == 0 {
        return Err(AllocError::ZeroSize);
    }
    if granularity == 0 || !granularity.is_power_of_two() {
        return Err(AllocError::InvalidGranularity);
    }
    let end_a = offset_a
        .checked_add(size_a - 1)
        .ok_or(AllocError::ArithmeticOverflow)?;
    Ok(page_index(end_a, granularity) == page_index(offset_b, granularity))
}

/// Reference zero-unsafe GPU free-list sub-allocator matching the Lean 4 `GpuSuballocVerify`
/// specification (`Alignment.lean`, `Granularity.lean`, `FreeList.lean`).
#[derive(Debug, Clone)]
pub struct GpuFreeListAllocator {
    heap_size: u64,
    buffer_image_granularity: u64,
    next_handle: u64,
    /// Live allocations indexed by start offset for O(log n) predecessor/successor granularity checks.
    live_by_offset: BTreeMap<u64, Allocation>,
    /// Handle-to-offset index for O(log n) free and double-free detection.
    offset_by_handle: BTreeMap<NonZeroU64, u64>,
    /// Sorted disjoint free blocks.
    free_blocks: Vec<FreeBlock>,
    /// Tracks freed handles explicitly to distinguish double-free from never-issued handles.
    freed_handles: BTreeMap<NonZeroU64, ()>,
}

impl GpuFreeListAllocator {
    /// Construct a new sub-allocator managing `[0, heap_size)` with power-of-two
    /// `buffer_image_granularity`.
    pub fn new(heap_size: u64, buffer_image_granularity: u64) -> Result<Self, AllocError> {
        if buffer_image_granularity == 0 || !buffer_image_granularity.is_power_of_two() {
            return Err(AllocError::InvalidGranularity);
        }
        let free_blocks = if heap_size == 0 {
            Vec::new()
        } else {
            vec![FreeBlock {
                offset: 0,
                size: heap_size,
            }]
        };
        Ok(Self {
            heap_size,
            buffer_image_granularity,
            next_handle: 1,
            live_by_offset: BTreeMap::new(),
            offset_by_handle: BTreeMap::new(),
            free_blocks,
            freed_handles: BTreeMap::new(),
        })
    }

    #[must_use]
    pub const fn heap_size(&self) -> u64 {
        self.heap_size
    }

    #[must_use]
    pub const fn granularity(&self) -> u64 {
        self.buffer_image_granularity
    }

    #[must_use]
    pub fn live_count(&self) -> usize {
        self.live_by_offset.len()
    }

    #[must_use]
    pub fn free_block_count(&self) -> usize {
        self.free_blocks.len()
    }

    #[must_use]
    pub fn free_blocks(&self) -> &[FreeBlock] {
        &self.free_blocks
    }

    #[must_use]
    pub fn live_bytes(&self) -> u64 {
        self.live_by_offset.values().map(|a| a.size).sum()
    }

    #[must_use]
    pub fn free_bytes(&self) -> u64 {
        self.free_blocks.iter().map(|b| b.size).sum()
    }

    /// Allocate `req_size` bytes aligned to power-of-two `alignment` with Vulkan
    /// `bufferImageGranularity` separation against both predecessor and successor live ranges.
    pub fn allocate(
        &mut self,
        req_size: u64,
        alignment: u64,
        tiling: ResourceTiling,
    ) -> Result<Allocation, AllocError> {
        if req_size == 0 {
            return Err(AllocError::ZeroSize);
        }
        if alignment == 0 || !alignment.is_power_of_two() {
            return Err(AllocError::InvalidAlignment);
        }
        if req_size > self.heap_size {
            return Err(AllocError::OutOfMemory);
        }
        if self.next_handle == u64::MAX {
            return Err(AllocError::OutOfMemory);
        }

        let mut chosen: Option<(usize, u64)> = None;

        for (idx, block) in self.free_blocks.iter().enumerate() {
            if block.size < req_size {
                continue;
            }
            let block_end = block.end_addr().ok_or(AllocError::ArithmeticOverflow)?;
            let mut candidate = match checked_align_up(block.offset, alignment) {
                Ok(off) => off,
                Err(AllocError::ArithmeticOverflow) => continue,
                Err(e) => return Err(e),
            };

            // Check immediately preceding live allocation for Vulkan bufferImageGranularity conflict.
            if let Some((_, prev)) = self.live_by_offset.range(..=block.offset).next_back() {
                if prev.tiling.conflicts_with(tiling)
                    && is_on_same_page(
                        prev.offset,
                        prev.size,
                        candidate,
                        self.buffer_image_granularity,
                    )?
                {
                    candidate = match checked_align_up(candidate, self.buffer_image_granularity) {
                        Ok(off) => off,
                        Err(AllocError::ArithmeticOverflow) => continue,
                        Err(e) => return Err(e),
                    };
                }
            }

            let candidate_end = match candidate.checked_add(req_size) {
                Some(end) => end,
                None => continue,
            };
            if candidate_end > block_end {
                continue;
            }

            // Check immediately following live allocation for Vulkan bufferImageGranularity conflict.
            if let Some((_, next)) = self.live_by_offset.range(candidate_end..).next() {
                if tiling.conflicts_with(next.tiling)
                    && is_on_same_page(
                        candidate,
                        req_size,
                        next.offset,
                        self.buffer_image_granularity,
                    )?
                {
                    continue;
                }
            }

            chosen = Some((idx, candidate));
            break;
        }

        let (free_idx, aligned_offset) = chosen.ok_or(AllocError::OutOfMemory)?;
        let free_blk = self.free_blocks[free_idx];
        let free_end = free_blk.end_addr().ok_or(AllocError::ArithmeticOverflow)?;
        let alloc_end = aligned_offset
            .checked_add(req_size)
            .ok_or(AllocError::ArithmeticOverflow)?;

        // Split free_blk into optional prefix and optional suffix free fragments.
        let mut replacements = Vec::with_capacity(2);
        if free_blk.offset < aligned_offset {
            replacements.push(FreeBlock {
                offset: free_blk.offset,
                size: aligned_offset - free_blk.offset,
            });
        }
        if alloc_end < free_end {
            replacements.push(FreeBlock {
                offset: alloc_end,
                size: free_end - alloc_end,
            });
        }
        self.free_blocks.splice(free_idx..=free_idx, replacements);

        let handle = NonZeroU64::new(self.next_handle).ok_or(AllocError::ArithmeticOverflow)?;
        self.next_handle = self
            .next_handle
            .checked_add(1)
            .ok_or(AllocError::ArithmeticOverflow)?;

        let alloc = Allocation {
            handle,
            offset: aligned_offset,
            size: req_size,
            alignment,
            tiling,
        };
        self.live_by_offset.insert(aligned_offset, alloc);
        self.offset_by_handle.insert(handle, aligned_offset);

        Ok(alloc)
    }

    /// Free a live allocation handle and coalesce adjacent touching free blocks.
    pub fn free(&mut self, handle: NonZeroU64) -> Result<(), AllocError> {
        let Some(offset) = self.offset_by_handle.remove(&handle) else {
            if self.freed_handles.contains_key(&handle) {
                return Err(AllocError::DoubleFree);
            }
            return Err(AllocError::InvalidHandle);
        };

        let alloc = self
            .live_by_offset
            .remove(&offset)
            .ok_or(AllocError::InvalidHandle)?;
        self.freed_handles.insert(handle, ());

        let returned = FreeBlock {
            offset: alloc.offset,
            size: alloc.size,
        };
        let insert_pos = self
            .free_blocks
            .partition_point(|blk| blk.offset < returned.offset);
        self.free_blocks.insert(insert_pos, returned);
        self.coalesce_free_blocks();

        Ok(())
    }

    fn coalesce_free_blocks(&mut self) {
        if self.free_blocks.len() < 2 {
            return;
        }
        let mut merged: Vec<FreeBlock> = Vec::with_capacity(self.free_blocks.len());
        for blk in self.free_blocks.drain(..) {
            if let Some(last) = merged.last_mut() {
                if last.offset.checked_add(last.size) == Some(blk.offset) {
                    last.size += blk.size;
                    continue;
                }
            }
            merged.push(blk);
        }
        self.free_blocks = merged;
    }

    /// Runtime verifier checking every theorem proved in `GpuSuballocVerify` plus Vulkan
    /// `bufferImageGranularity` non-aliasing across all live allocations.
    pub fn assert_invariants(&self, require_coalesced_free: bool) {
        let mut live_total: u64 = 0;
        let mut prev_live: Option<Allocation> = None;

        for (&offset_key, &alloc) in &self.live_by_offset {
            assert_eq!(offset_key, alloc.offset, "live map key mismatch");
            assert!(alloc.size > 0, "live block must have positive size");
            assert_eq!(
                alloc.offset % alloc.alignment,
                0,
                "live block misaligned: offset={} align={}",
                alloc.offset,
                alloc.alignment
            );
            let end = alloc
                .offset
                .checked_add(alloc.size)
                .expect("live block end overflow");
            assert!(
                end <= self.heap_size,
                "live block out of bounds: end={} heap={}",
                end,
                self.heap_size
            );
            assert_eq!(
                self.offset_by_handle.get(&alloc.handle).copied(),
                Some(alloc.offset),
                "handle index mismatch"
            );

            if let Some(prev) = prev_live {
                let prev_end = prev.offset + prev.size;
                assert!(
                    prev_end <= alloc.offset,
                    "overlapping live blocks: {:?} and {:?}",
                    prev,
                    alloc
                );
                if prev.tiling.conflicts_with(alloc.tiling) {
                    let prev_page = page_index(prev_end - 1, self.buffer_image_granularity);
                    let cur_page = page_index(alloc.offset, self.buffer_image_granularity);
                    assert!(
                        prev_page < cur_page,
                        "Vulkan bufferImageGranularity violation between {:?} (page {}) and {:?} (page {})",
                        prev,
                        prev_page,
                        alloc,
                        cur_page
                    );
                }
            }
            prev_live = Some(alloc);
            live_total = live_total
                .checked_add(alloc.size)
                .expect("live byte sum overflow");
        }

        assert_eq!(
            self.live_by_offset.len(),
            self.offset_by_handle.len(),
            "live/handle map cardinality mismatch"
        );

        let mut free_total: u64 = 0;
        let mut prev_free_end: Option<u64> = None;
        for &blk in &self.free_blocks {
            assert!(blk.size > 0, "free block must have positive size");
            let end = blk
                .offset
                .checked_add(blk.size)
                .expect("free block end overflow");
            assert!(
                end <= self.heap_size,
                "free block out of bounds: end={} heap={}",
                end,
                self.heap_size
            );
            if let Some(p_end) = prev_free_end {
                if require_coalesced_free {
                    assert!(
                        p_end < blk.offset,
                        "uncoalesced adjacent free blocks: prev_end={} next_offset={}",
                        p_end,
                        blk.offset
                    );
                } else {
                    assert!(
                        p_end <= blk.offset,
                        "overlapping free blocks: prev_end={} next_offset={}",
                        p_end,
                        blk.offset
                    );
                }
            }
            prev_free_end = Some(end);

            // Confirm free block does not overlap any live allocation.
            if let Some((_, prev_live_blk)) = self.live_by_offset.range(..=blk.offset).next_back() {
                assert!(
                    prev_live_blk.offset + prev_live_blk.size <= blk.offset,
                    "live block overlaps free block from left"
                );
            }
            if let Some((_, next_live_blk)) = self.live_by_offset.range(blk.offset..).next() {
                assert!(
                    end <= next_live_blk.offset,
                    "free block overlaps live block from right"
                );
            }

            free_total = free_total
                .checked_add(blk.size)
                .expect("free byte sum overflow");
        }

        assert_eq!(
            live_total + free_total,
            self.heap_size,
            "VRAM byte conservation violated: live={} free={} heap={}",
            live_total,
            free_total,
            self.heap_size
        );
    }
}

/// Deterministic xorshift64* PRNG (zero external crate dependencies).
#[derive(Debug, Clone)]
pub struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        let init = if seed == 0 {
            0x9e37_79b9_7f4a_7c15
        } else {
            seed
        };
        Self { state: init }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn gen_range(&mut self, upper_exclusive: u64) -> u64 {
        self.next_u64() % upper_exclusive
    }
}

/// Summary statistics from a deterministic randomized stress campaign.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StressSummary {
    pub total_ops: usize,
    pub alloc_attempts: usize,
    pub alloc_successes: usize,
    pub alloc_oom: usize,
    pub free_ops: usize,
    pub double_frees_rejected: usize,
    pub overflow_attacks_rejected: usize,
    pub peak_live_allocations: usize,
    pub final_free_blocks: usize,
    pub final_free_bytes: u64,
}

/// Execute `stress_ops` deterministic randomized and adversarial operations, then drain every
/// remaining live handle and assert the heap coalesces back to one single block covering 100% of
/// VRAM with zero leaked bytes.
pub fn run_stress_campaign(
    heap_size: u64,
    granularity: u64,
    stress_ops: usize,
    seed: u64,
) -> StressSummary {
    let mut alloc = GpuFreeListAllocator::new(heap_size, granularity)
        .expect("valid heap and granularity configuration");
    let mut rng = DeterministicRng::new(seed);
    let mut live_handles: Vec<NonZeroU64> = Vec::new();
    let mut retired_handles: Vec<NonZeroU64> = Vec::new();

    let mut alloc_attempts = 0usize;
    let mut alloc_successes = 0usize;
    let mut alloc_oom = 0usize;
    let mut free_ops = 0usize;
    let mut double_frees_rejected = 0usize;
    let mut overflow_attacks_rejected = 0usize;
    let mut peak_live_allocations = 0usize;

    // Power-of-two alignments from 1 byte up to 65,536 bytes (2^0 ..= 2^16).
    const MAX_ALIGN_SHIFT: u64 = 17;

    for step in 0..stress_ops {
        let roll = rng.gen_range(100);

        if roll < 4 {
            // Adversarial overflow / malformed input attacks.
            let attack_kind = rng.gen_range(4);
            let res = match attack_kind {
                0 => alloc.allocate(u64::MAX, 4096, ResourceTiling::Optimal),
                1 => alloc.allocate(u64::MAX - 4095, 4096, ResourceTiling::Linear),
                2 => alloc.allocate(0, 256, ResourceTiling::Linear),
                _ => alloc.allocate(512, 300, ResourceTiling::Optimal),
            };
            assert!(res.is_err(), "adversarial request must fail safely");
            overflow_attacks_rejected += 1;
            alloc.assert_invariants(false);
        } else if roll < 8 && !retired_handles.is_empty() {
            // Adversarial double-free attack on a previously freed handle.
            let idx = (rng.next_u64() as usize) % retired_handles.len();
            let stale = retired_handles[idx];
            assert_eq!(
                alloc.free(stale),
                Err(AllocError::DoubleFree),
                "double free must be rejected"
            );
            double_frees_rejected += 1;
            alloc.assert_invariants(false);
        } else if (roll < 62 || live_handles.is_empty()) && live_handles.len() < 256 {
            // Randomized allocation with mixed power-of-two alignments 1..=65536 and
            // alternating Linear / Optimal tiling.
            let align_shift = rng.gen_range(MAX_ALIGN_SHIFT);
            let alignment = 1u64 << align_shift;
            let req_size = match rng.gen_range(5) {
                0 => 1 + rng.gen_range(128),
                1 => 129 + rng.gen_range(4096),
                2 => 4097 + rng.gen_range(32_768),
                3 => 32_769 + rng.gen_range(131_072),
                _ => alignment,
            };
            let tiling = if (step % 2 == 0) ^ (rng.gen_range(2) == 1) {
                ResourceTiling::Linear
            } else {
                ResourceTiling::Optimal
            };

            alloc_attempts += 1;
            match alloc.allocate(req_size, alignment, tiling) {
                Ok(a) => {
                    assert_eq!(a.offset % alignment, 0);
                    assert_eq!(a.size, req_size);
                    assert_eq!(a.tiling, tiling);
                    live_handles.push(a.handle);
                    alloc_successes += 1;
                    if live_handles.len() > peak_live_allocations {
                        peak_live_allocations = live_handles.len();
                    }
                }
                Err(AllocError::OutOfMemory) => {
                    alloc_oom += 1;
                }
                Err(other) => panic!("unexpected allocation error during stress op: {other:?}"),
            }
            alloc.assert_invariants(false);
        } else {
            // Free a random live handle and verify strict coalescing + exact byte conservation.
            let idx = (rng.next_u64() as usize) % live_handles.len();
            let handle = live_handles.swap_remove(idx);
            alloc.free(handle).expect("live handle must free cleanly");
            retired_handles.push(handle);
            free_ops += 1;
            alloc.assert_invariants(true);
        }
    }

    // Drain every remaining live handle and prove 0% fragmentation leak (1 single coalesced block).
    while let Some(handle) = live_handles.pop() {
        alloc.free(handle).expect("drain free must succeed");
        free_ops += 1;
        alloc.assert_invariants(true);
    }

    assert_eq!(alloc.live_count(), 0);
    assert_eq!(alloc.live_bytes(), 0);
    assert_eq!(alloc.free_bytes(), heap_size);
    assert_eq!(alloc.free_block_count(), 1);
    assert_eq!(
        alloc.free_blocks(),
        &[FreeBlock {
            offset: 0,
            size: heap_size
        }]
    );

    StressSummary {
        total_ops: stress_ops,
        alloc_attempts,
        alloc_successes,
        alloc_oom,
        free_ops,
        double_frees_rejected,
        overflow_attacks_rejected,
        peak_live_allocations,
        final_free_blocks: alloc.free_block_count(),
        final_free_bytes: alloc.free_bytes(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vulkan_buffer_image_granularity_separates_linear_and_optimal() {
        let mut alloc = GpuFreeListAllocator::new(65_536, 4096).expect("init");

        let buf = alloc
            .allocate(100, 16, ResourceTiling::Linear)
            .expect("linear buffer");
        assert_eq!(buf.offset, 0);

        // Next allocation is an optimal image: must be pushed onto granularity page 1 (offset 4096).
        let img = alloc
            .allocate(128, 64, ResourceTiling::Optimal)
            .expect("optimal image");
        assert_eq!(img.offset, 4096);
        assert_eq!(img.offset % 64, 0);

        // Another optimal image immediately after img can share page 1 (same tiling, no conflict).
        let img2 = alloc
            .allocate(128, 64, ResourceTiling::Optimal)
            .expect("second optimal image");
        assert_eq!(img2.offset, 4096 + 128);

        // A small linear buffer safely reuses the prefix free fragment on page 0 (adjacent only to
        // linear `buf` on page 0, strictly before optimal `img` on page 1).
        let buf_reuse = alloc
            .allocate(64, 16, ResourceTiling::Linear)
            .expect("linear buffer reuses same-tiling page 0 hole");
        assert_eq!(buf_reuse.offset, 112);
        assert_eq!(page_index(buf_reuse.offset + buf_reuse.size - 1, 4096), 0);

        // A larger linear buffer that cannot fit in the page 0 remainder must skip past optimal
        // `img`/`img2` on page 1 and land on page 2 (offset 8192).
        let buf2 = alloc
            .allocate(4096, 16, ResourceTiling::Linear)
            .expect("second linear buffer");
        assert_eq!(buf2.offset, 8192);

        alloc.assert_invariants(false);

        // Free all and verify exact single-block coalescing.
        for h in [
            img.handle,
            buf2.handle,
            buf.handle,
            buf_reuse.handle,
            img2.handle,
        ] {
            alloc.free(h).expect("free");
            alloc.assert_invariants(true);
        }
        assert_eq!(
            alloc.free_blocks(),
            &[FreeBlock {
                offset: 0,
                size: 65_536
            }]
        );
    }

    #[test]
    fn alignment_exceeding_granularity_stays_aligned_and_page_separated() {
        let mut alloc = GpuFreeListAllocator::new(262_144, 4096).expect("init");
        let a = alloc
            .allocate(300, 16, ResourceTiling::Linear)
            .expect("linear");
        let b = alloc
            .allocate(512, 65_536, ResourceTiling::Optimal)
            .expect("64k aligned optimal");
        assert_eq!(b.offset, 65_536);
        assert_eq!(b.offset % 65_536, 0);
        assert!(page_index(a.offset + a.size - 1, 4096) < page_index(b.offset, 4096));
        alloc.assert_invariants(false);
    }

    #[test]
    fn successor_granularity_conflict_prevents_page_aliasing_in_hole() {
        // Create two Optimal allocations separated by a hole inside page 0, then request a Linear
        // buffer: it must not land inside page 0 where it would share a granularity page with the
        // successor Optimal allocation!
        let mut alloc = GpuFreeListAllocator::new(32_768, 4096).expect("init");
        let a = alloc
            .allocate(256, 256, ResourceTiling::Optimal)
            .expect("first optimal");
        let b = alloc
            .allocate(256, 256, ResourceTiling::Optimal)
            .expect("second optimal");
        assert_eq!(a.offset, 0);
        assert_eq!(b.offset, 256);

        alloc.free(a.handle).expect("free first optimal");
        alloc.assert_invariants(true);

        // Hole [0, 256) is on page 0 and immediately precedes Optimal block `b` at [256, 512) on page 0.
        // A Linear allocation of 128 bytes MUST skip the hole and land on page 1 (offset 4096).
        let lin = alloc
            .allocate(128, 64, ResourceTiling::Linear)
            .expect("linear skips conflicting hole");
        assert_eq!(lin.offset, 4096);
        alloc.assert_invariants(false);
    }

    #[test]
    fn overflow_and_double_free_attacks_rejected_cleanly() {
        assert_eq!(
            checked_align_up(u64::MAX, 4096),
            Err(AllocError::ArithmeticOverflow)
        );
        assert_eq!(
            checked_align_up((1u64 << 63) + 1, 1u64 << 63),
            Err(AllocError::ArithmeticOverflow)
        );
        assert_eq!(checked_align_up(64, 0), Err(AllocError::InvalidAlignment));
        assert_eq!(checked_align_up(64, 3), Err(AllocError::InvalidAlignment));

        let mut alloc = GpuFreeListAllocator::new(16_384, 4096).expect("init");
        assert_eq!(
            alloc.allocate(u64::MAX, 4096, ResourceTiling::Linear),
            Err(AllocError::OutOfMemory)
        );
        assert_eq!(
            alloc.allocate(0, 64, ResourceTiling::Linear),
            Err(AllocError::ZeroSize)
        );
        assert_eq!(
            alloc.allocate(64, 48, ResourceTiling::Linear),
            Err(AllocError::InvalidAlignment)
        );

        let a = alloc
            .allocate(1024, 256, ResourceTiling::Linear)
            .expect("valid alloc");
        // With offset 0 occupied, requesting 1<<63 alignment overflows heap bounds cleanly.
        assert_eq!(
            alloc.allocate(64, 1u64 << 63, ResourceTiling::Optimal),
            Err(AllocError::OutOfMemory)
        );
        alloc.free(a.handle).expect("first free succeeds");
        assert_eq!(alloc.free(a.handle), Err(AllocError::DoubleFree));
        assert_eq!(
            alloc.free(NonZeroU64::new(999_999).expect("nonzero")),
            Err(AllocError::InvalidHandle)
        );
        alloc.assert_invariants(true);
    }

    #[test]
    fn deterministic_12000_op_stress_campaign_drains_to_single_block() {
        let summary = run_stress_campaign(16 * 1024 * 1024, 4096, 12_000, 0x2026_1219_CAFE_BABE);
        assert_eq!(summary.total_ops, 12_000);
        assert!(summary.alloc_successes > 5_000);
        assert!(summary.free_ops > 5_000);
        assert!(summary.double_frees_rejected > 200);
        assert!(summary.overflow_attacks_rejected > 200);
        assert_eq!(summary.final_free_blocks, 1);
        assert_eq!(summary.final_free_bytes, 16 * 1024 * 1024);
    }

    #[test]
    fn tight_heap_high_contention_granularity_stress() {
        // Tight 256 KiB heap with 4096 granularity forces frequent OOMs, boundary splits, and
        // predecessor/successor granularity page conflicts.
        let summary = run_stress_campaign(256 * 1024, 4096, 4_000, 0x0BAD_F00D_1234_5678);
        assert_eq!(summary.total_ops, 4_000);
        assert!(summary.alloc_oom > 100);
        assert_eq!(summary.final_free_blocks, 1);
        assert_eq!(summary.final_free_bytes, 256 * 1024);
    }
}
