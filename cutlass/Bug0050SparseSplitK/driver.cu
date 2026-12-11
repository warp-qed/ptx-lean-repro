#include <cstdint>

// CUTLASS BUG-0050 (PR #3625 / Issue #3533):
// SparseGemm Split-K E metadata column offset missing `/ kElementsPerElementE`
// (`include/cutlass/gemm/kernel/sparse_gemm.h`).
//
// Parameters:
//   - kSparse = 2 (2:4 structured sparsity)
//   - kElementsPerElementE = 8 (f16: 128 / 16 = 8)
//   - Launch: gridDim = (1, 1, 2) (split_k_slices = 2), blockDim = (1, 1, 1)
//
// Note on nvcc -> PTX-Lean frontend admission workarounds:
//   1. Non-restrict pointers avoid `ld.global.nc.u32` (PTX-Lean rejects `.nc`).
//   2. `asm("" : "+r"(b_base))` prevents NVVM from fusing `4*k + (meta & 3)` into
//      `bfi.b32` (PTX-Lean does not admit `bfi`).
//   3. Standard `atomicAdd` emits `atom.global.add.u32` (weak/no scope); we use
//      `cuda::atomic_ref` / inline `atom.global.relaxed.gpu.add.u32` on the
//      `cvta.to.global.u64`-converted pointer so inter-CTA ordering is explicit.

static constexpr uint32_t kSparse = 2u;
static constexpr uint32_t kElementsPerElementE = 8u;

#ifdef BUGGY_VERSION
extern "C" __global__ __launch_bounds__(1)
void bug0050_sparse_splitk_buggy(
    uint32_t* A,
    uint32_t* B,
    uint32_t* E,
    uint32_t* C,
    uint32_t gemm_k_size)
{
    uint32_t k = blockIdx.z;
    // BUG-0050: missing `/ kElementsPerElementE`
    uint32_t e_off = (k * gemm_k_size) / kSparse;
    uint32_t meta = E[e_off];
    uint32_t sel0 = meta & 3u;
    uint32_t sel1 = (meta >> 2u) & 3u;
    uint32_t a0 = A[2u * k];
    uint32_t a1 = A[2u * k + 1u];
    uint32_t b_base = 4u * k;
    asm("" : "+r"(b_base));
    uint32_t b0 = B[b_base + sel0];
    uint32_t b1 = B[b_base + sel1];
    uint32_t partial = a0 * b0 + a1 * b1;
    uint64_t c_glob;
    uint32_t old;
    asm volatile(
        "cvta.to.global.u64 %0, %2;\n\t"
        "atom.global.relaxed.gpu.add.u32 %1, [%0], %3;"
        : "=l"(c_glob), "=r"(old)
        : "l"(C), "r"(partial)
        : "memory");
    (void)old;
}
#endif

#ifdef FIXED_VERSION
extern "C" __global__ __launch_bounds__(1)
void bug0050_sparse_splitk_fixed(
    uint32_t* A,
    uint32_t* B,
    uint32_t* E,
    uint32_t* C,
    uint32_t gemm_k_size)
{
    uint32_t k = blockIdx.z;
    // PR #3625 fix: divide by kElementsPerElementE (= 8)
    uint32_t e_off = (k * gemm_k_size) / kSparse / kElementsPerElementE;
    uint32_t meta = E[e_off];
    uint32_t sel0 = meta & 3u;
    uint32_t sel1 = (meta >> 2u) & 3u;
    uint32_t a0 = A[2u * k];
    uint32_t a1 = A[2u * k + 1u];
    uint32_t b_base = 4u * k;
    asm("" : "+r"(b_base));
    uint32_t b0 = B[b_base + sel0];
    uint32_t b1 = B[b_base + sel1];
    uint32_t partial = a0 * b0 + a1 * b1;
    uint64_t c_glob;
    uint32_t old;
    asm volatile(
        "cvta.to.global.u64 %0, %2;\n\t"
        "atom.global.relaxed.gpu.add.u32 %1, [%0], %3;"
        : "=l"(c_glob), "=r"(old)
        : "l"(C), "r"(partial)
        : "memory");
    (void)old;
}
#endif
