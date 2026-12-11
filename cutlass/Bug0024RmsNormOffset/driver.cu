#include <stdint.h>

// CUTLASS BUG-0024 (PR #3926): Blackwell RMSNorm 32-bit block-index offset overflow.
//
// In upstream examples/python/CuTeDSL/blackwell/rmsnorm.py, computing
// `bidx * rows_per_block * N` in 32-bit integer arithmetic before widening to a
// 64-bit pointer offset overflows when `bidx * rows_per_block * N >= 2^32`
// (or wraps negative at 2^31 in signed arithmetic), causing CTA >= 1 to alias
// row 0 and leave its own output slice unwritten.
//
// Launch geometry: gridDim = (2, 1, 1), blockDim = (2, 1, 1).
// Each CTA computes exact warp RMSNorm over its 2-element row:
//   y_i = x_i * rsqrt(0.5f * (x_0^2 + x_1^2) + 1.0f)
// using shfl.sync.bfly.b32 (member mask 0x3) and rsqrt.approx.f32.

extern "C" __global__ __launch_bounds__(2) void rmsnorm_offset_kernel(
    const float* x,
    float* out,
    uint32_t rows_per_block,
    uint32_t N) {
  uint32_t bidx = blockIdx.x;
  uint32_t tidx = threadIdx.x;

#ifdef BUGGY_VERSION
  // Pre-PR #3926: 32-bit multiplication overflows before widening to 64-bit!
  uint32_t cta_off32 = (bidx * rows_per_block) * N;
  uint64_t idx = (uint64_t)cta_off32 + (uint64_t)tidx;
#else
  // Post-PR #3926: widen bidx to 64-bit before multiplying by rows_per_block and N!
  uint64_t cta_off64 = ((uint64_t)bidx * (uint64_t)rows_per_block) * (uint64_t)N;
  uint64_t idx = cta_off64 + (uint64_t)tidx;
#endif

  float val = x[idx];
  float sq = val * val;
  float partner_sq = __shfl_xor_sync(0x3u, sq, 1);
  float sum_sq = sq + partner_sq;
  float mean_sq = sum_sq * 0.5f;
  float denom = mean_sq + 1.0f;
  float inv_rms = rsqrtf(denom);
  out[idx] = val * inv_rms;
}
