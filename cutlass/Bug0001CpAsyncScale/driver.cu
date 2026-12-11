#include <cstdint>

// Faithful 2-stage, 4-thread reduction of CUTLASS BUG-0001 (PR #3816,
// sm100_blockwise_umma_builder.inl):
// - Shared memory holds 2 contiguous pipeline stages of `scales_per_tile = 2`
//   4-byte scale factors each: stage 0 at smem[0..1], stage 1 at smem[2..3].
// - Step 1 pre-populates smem[0..3] with initial stage contents (`smem[2..3]`
//   hold live stage-1 scales).
// - Step 2 asynchronously refills stage 0 (`smem[0..1]`) via `cp.async`:
//   * BUGGY_VERSION (pre-PR #3816): hardcodes full 4-thread copy width without
//     clamping to `scales_per_tile = 2`, so out-of-tile lanes 2, 3 overwrite
//     stage 1 (`smem[2..3]`) with out-of-tile global data `stage0_gmem[2..3]`.
//   * FIXED_VERSION (post-PR #3816): clamps copy width to
//     `min(blockDim.x, scales_per_tile) = 2` (`tid < 2`), leaving stage 1 intact.
// - Step 3 synchronizes the CTA (`bar.sync 0`) and reads the opposite stage
//   (`smem[tid ^ 2]`) out to `out[tid ^ 2]`, verifying both `cp.async` completion
//   and cross-thread shared-memory publication.

__device__ __forceinline__ void cp_async_ca_4(uint32_t smem_addr, const uint32_t* gmem_ptr) {
  asm volatile("cp.async.ca.shared::cta.global [%0], [%1], 4;\n"
               "cp.async.commit_group;\n"
               "cp.async.wait_group 0;\n"
               :: "r"(smem_addr), "l"(gmem_ptr) : "memory");
}

extern "C" __global__ __launch_bounds__(4)
void bug0001_cp_async_scale(
    const uint32_t* stage0_gmem,
    const uint32_t* prev_smem_gmem,
    uint32_t* out) {
  __shared__ uint32_t smem[4];
  uint32_t tid = threadIdx.x;
  uint32_t smem_base = static_cast<uint32_t>(__cvta_generic_to_shared(smem));

  // Step 1: Pre-populate both pipeline stages (smem[2..3] hold live stage 1 scales).
  smem[tid] = prev_smem_gmem[tid];

  // Step 2: Refill pipeline stage 0 (smem[0..1]) via cp.async.
#ifdef BUGGY_VERSION
  // Pre-PR #3816: hardcodes full copy-group width without clamping to scales_per_tile.
  cp_async_ca_4(smem_base + tid * 4u, stage0_gmem + tid);
#else
  // Post-PR #3816: clamps copy-group width to min(blockDim.x, scales_per_tile) = 2.
  if (tid < 2u) {
    cp_async_ca_4(smem_base + tid * 4u, stage0_gmem + tid);
  }
#endif

  // Step 3: CTA barrier and cross-thread observation of both stages.
  __syncthreads();
  uint32_t peer = tid ^ 2u;
  out[peer] = smem[peer];
}
