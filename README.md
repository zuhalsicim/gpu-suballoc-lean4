# gpu-suballoc-lean4

Constructive Lean 4.36.0 proofs and a zero-unsafe Rust reference implementation for a free-list GPU memory sub-allocator with Vulkan `bufferImageGranularity` hazard avoidance.

## Quickstart

```bash
cd lean && lake build
lake env lean GpuSuballocVerify/AxiomCheck.lean
cd ../rust-harness && cargo test
```

## Upstream Alignment

The formal model and Rust reference sub-allocator are aligned with [`Traverse-Research/gpu-allocator`](https://github.com/Traverse-Research/gpu-allocator). The following upstream files were inspected to match real Vulkan and DirectX 12 sub-allocation rules:

- `src/allocator/free_list_allocator/mod.rs`: `FreeListAllocator`, `align_down`, `align_up`, `is_on_same_page`, `has_granularity_conflict`, `allocate`, `free`, and `merge_free_chunks`.
- `src/allocator/mod.rs`: `AllocationType::{Free, Linear, NonLinear}` and the `SubAllocator` trait.
- `src/allocator/dedicated_block_allocator/mod.rs`: `DedicatedBlockAllocator` single-block allocation contract.
- `src/vulkan/mod.rs`: retrieval of `physical_device_properties.limits.buffer_image_granularity` and propagation into sub-allocator calls.
- `src/lib.rs`: top-level block sizing and allocator architecture.

In GPU renderers and ray-tracing pipelines, a sub-allocator carves individual buffers, optimal-tiled textures, and acceleration structures out of larger device memory blocks. Misaligned offsets, `u64` offset wraparound, overlapping live ranges, shared granularity pages between linear and optimal resources, or broken free-list coalescing can corrupt textures or trigger device-lost errors.

## Constructive Lean 4 Proof Suite (`lean/`)

Pinned to `leanprover/lean4:v4.36.0`. All **57 public theorems** are proved constructively with **zero `sorryAx`**, **zero `Classical.choice`**, **zero `Lean.ofReduceBool`**, **zero `Lean.trustCompiler`**, and zero custom axioms (checked on every CI run by `GpuSuballocVerify/AxiomCheck.lean`).

| Module | Theorems | Verified Properties |
| :--- | :---: | :--- |
| `GpuSuballocVerify/Alignment.lean` | 14 | Power-of-two positivity and divisibility ordering, `alignDown` bounds, `alignUp` bounds (`addr <= alignUp addr align`), exact alignment (`alignUp addr align % align = 0`), minimal padding (`alignUp addr align - addr < align`), idempotence, monotonicity, minimality, and divisor preservation. |
| `GpuSuballocVerify/Granularity.lean` | 11 | Vulkan `bufferImageGranularity` conflict rules between linear (`buffer`) and non-linear (`optimalImage`) resources, page-index equivalence with `alignDown`, proof that rounding a conflicting candidate up via `alignUp offset gran` strictly advances to a later granularity page, proof that power-of-two `align` alignment is preserved across the single granularity bump (both when `align <= gran` and when `gran < align`), and byte-level disjointness across conflicting granularity pages. |
| `GpuSuballocVerify/FreeList.lean` | 32 | Sorted disjoint GPU heap (`live` and `free` block lists with `size > 0`), aligned first-fit block splitting with optional prefix and suffix free fragments, deallocation with adjacent free-block coalescing, in-bounds containment (`offset + size <= heapSize`), pairwise live/live and live/free non-overlap, returned offset alignment and size guarantees, exact VRAM byte conservation (`totalBytes live + totalBytes free = heapSize`), and complete-drain coalescing back to a single `[0, heapSize)` block when all live allocations are freed. |
| `GpuSuballocVerify/AxiomCheck.lean` | 57 checks | Prints the exact axiom dependency list of every public theorem for CI enforcement. |

## Zero-Unsafe Rust Reference Sub-Allocator (`rust-harness/`)

`rust-harness/` is a standalone Rust crate with `#![forbid(unsafe_code)]`, `#![deny(clippy::unwrap_used)]`, and zero external crate dependencies.

- Implements `GpuFreeListAllocator` with checked `u64` arithmetic (`checked_add`), prefix/suffix free-block splitting, predecessor and successor Vulkan `bufferImageGranularity` checks, full adjacent free-block coalescing, and explicit double-free rejection.
- `assert_invariants` audits alignment, heap bounds, pairwise live/free disjointness, VRAM byte conservation, free-list coalescing, and Vulkan `bufferImageGranularity` page separation across all live neighbors after every operation.
- Runs **12,000 deterministic randomized and adversarial operations** on a 16 MiB heap (`bufferImageGranularity = 4096`, mixed power-of-two alignments `1..=65536`, alternating `Linear` and `Optimal` resources, `u64::MAX` overflow-attack requests, malformed inputs, and double-free attacks), plus an additional **4,000-operation high-contention stress test** on a 256 KiB heap (16,000 stress operations total across `cargo test`).
- Drains every live handle at the end of each campaign and verifies that the heap returns to a single coalesced free block covering 100% of VRAM with zero leaked bytes.

## Running Locally

### Lean 4 Proofs and Axiom Audit

```bash
cd lean
lake build
lake env lean GpuSuballocVerify/AxiomCheck.lean
```

### Rust Reference Sub-Allocator and Stress Harness

```bash
cd rust-harness
cargo fmt --check
cargo clippy --all-targets -- -D warnings
cargo test
cargo run
```

## Scope and Limits

- Models a single-block sorted free-list sub-allocator with power-of-two alignments and Vulkan `bufferImageGranularity` page separation between linear (`buffer`) and non-linear (`optimalImage`) resources.
- Multi-block pool growth, dedicated device allocations (`VkMemoryDedicatedAllocateInfo`), defragmentation, and driver-level `vkAllocateMemory` calls remain outside this formal model.

## License

MIT. See [LICENSE](LICENSE).
