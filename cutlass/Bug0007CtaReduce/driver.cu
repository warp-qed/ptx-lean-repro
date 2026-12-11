// Pinned upstream CUTLASS source for BUG-0007 (TGV::gqa::cta_reduce):
//   Repository : https://github.com/NVIDIA/cutlass
//   Header     : examples/93_blackwell_low_latency_gqa/tgv_gqa.cuh
//   Fix PR     : https://github.com/NVIDIA/cutlass/pull/3600
//   Buggy rev  : 246e9206cc1dce351fb8a90496effefdc86598a9 (pre-PR #3600)
//   Fixed rev  : bfd19ec53d8c23bd6c7d39e8689da58a63a38726 (PR #3600 merged)
//
// Compilation flags:
//   /usr/local/cuda-13.2/bin/nvcc -std=c++17 -arch=sm_90a -O2 -ptx \
//     -I<cutlass_header_variant> -I<cutlass_include> driver.cu -o <buggy|fixed>.ptx
//
// Calls unmodified upstream TGV::gqa::cta_reduce<TGV::gqa::ReduceOp::Sum, 2>
// twice in sequence on the same shared-memory scratch buffer (2 warps = 64 threads).
// Adding 0.0f avoids an NVVM int/u32 bitcast store peephole while keeping the
// exact barrier placement and reduction arithmetic intact.

#include "tgv_gqa.cuh"

extern "C" __global__ __launch_bounds__(64) void cta_reduce_sum_2round(
    const float* in0,
    const float* in1,
    float* out0,
    float* out1) {
  using namespace cute;
  __shared__ float scratch[2];
  auto smem = make_tensor(make_smem_ptr(scratch),
                          make_layout(make_shape(Int<2>{}, Int<1>{})));
  auto val0 = make_tensor<float>(make_shape(Int<1>{}));
  auto val1 = make_tensor<float>(make_shape(Int<1>{}));
  auto red0 = make_tensor<float>(make_shape(Int<1>{}));
  auto red1 = make_tensor<float>(make_shape(Int<1>{}));
  cutlass::arch::NamedBarrier barrier(
      64, cutlass::arch::ReservedNamedBarriers::EpilogueBarrier);

  val0(0) = in0[threadIdx.x];
  TGV::gqa::cta_reduce<TGV::gqa::ReduceOp::Sum, 2>(
      val0, red0, threadIdx.x / 32, smem, barrier);
  out0[threadIdx.x] = red0(0) + 0.0f;

  val1(0) = in1[threadIdx.x];
  TGV::gqa::cta_reduce<TGV::gqa::ReduceOp::Sum, 2>(
      val1, red1, threadIdx.x / 32, smem, barrier);
  out1[threadIdx.x] = red1(0) + 0.0f;
}
