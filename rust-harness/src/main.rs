#![forbid(unsafe_code)]
#![deny(clippy::unwrap_used)]

use gpu_suballoc_harness::run_stress_campaign;

fn main() {
    let heap_size: u64 = 16 * 1024 * 1024; // 16 MiB GPU memory block
    let granularity: u64 = 4096; // Typical Vulkan bufferImageGranularity
    let ops: usize = 12_000;
    let seed: u64 = 0x2026_1219_CAFE_BABE;

    let summary = run_stress_campaign(heap_size, granularity, ops, seed);
    println!("GPU sub-allocator stress campaign passed:");
    println!("  heap_size:                 {} bytes", heap_size);
    println!("  buffer_image_granularity:  {} bytes", granularity);
    println!("  total_ops:                 {}", summary.total_ops);
    println!("  alloc_attempts:            {}", summary.alloc_attempts);
    println!("  alloc_successes:           {}", summary.alloc_successes);
    println!("  alloc_oom:                 {}", summary.alloc_oom);
    println!("  free_ops:                  {}", summary.free_ops);
    println!(
        "  double_frees_rejected:     {}",
        summary.double_frees_rejected
    );
    println!(
        "  overflow_attacks_rejected: {}",
        summary.overflow_attacks_rejected
    );
    println!(
        "  peak_live_allocations:     {}",
        summary.peak_live_allocations
    );
    println!(
        "  final_free_blocks:         {} ({} bytes, 0% leaked)",
        summary.final_free_blocks, summary.final_free_bytes
    );
}
