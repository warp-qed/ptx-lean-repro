#include <stdint.h>

extern "C" __global__ void bug0018_pipeline_tail(
    uint32_t* A,
    uint32_t* out,
    uint32_t k_tile_count) {
  __shared__ uint32_t smem[17];

  uint32_t tid = threadIdx.x;
  uint32_t flag_addr = static_cast<uint32_t>(__cvta_generic_to_shared(&smem[16]));

  if (tid == 0u) {
    uint32_t i = 0u;
    while (i < k_tile_count) {
      smem[i] = A[i];
      asm volatile("" : "+r"(i));
      i += 1u;
    }
    uint32_t one = 1u;
    asm volatile("st.release.cta.shared.u32 [%0], %1;" :: "r"(flag_addr), "r"(one) : "memory");
  }

  asm volatile("" : "+r"(tid));

  if (tid != 0u) {
    uint32_t ready = 0u;
    do {
      asm volatile("ld.acquire.cta.shared.u32 %0, [%1];" : "=r"(ready) : "r"(flag_addr) : "memory");
    } while (ready == 0u);

    // Phase 1: Prologue — consume tile 0, decrement remaining tile count (CUTLASS line 924)
    uint32_t acc = smem[0];
    uint32_t idx = 1u;
    uint32_t rem = k_tile_count - 1u;

    // Phase 2: Main loop — consume while rem > 1 (CUTLASS line 927)
    while (rem > 1u) {
      acc += smem[idx];
      asm volatile("" : "+r"(rem));
      idx += 1u;
      rem -= 1u;
    }

    // Phase 3: Tail — CUTLASS PR #2275 adds `if (rem == 1u)` guard (line 1004)
#ifdef BUGGY_NO_TAIL_GUARD
    {
      acc += smem[idx];
    }
#else
    if (rem == 1u) {
      acc += smem[idx];
    }
#endif

    out[0] = acc;
  }
}
