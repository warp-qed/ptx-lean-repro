#include <cstdint>

extern "C" __global__ void bit_and_reduce_buggy(
    const uint8_t* ptr,
    uint32_t N,
    uint8_t* out) {
  uint32_t nbytes = (N + 7u) >> 3;
  uint32_t item = 0u;
  #pragma unroll 1
  for (uint32_t b = 0u; b < nbytes; ++b) {
    uint32_t bits = ptr[b];
    if (bits == 0u) {
      item = 1u;
    }
  }
  out[0] = (uint8_t)(item == 0u ? 1u : 0u);
}

extern "C" __global__ void bit_and_reduce_fixed(
    const uint8_t* ptr,
    uint32_t N,
    uint8_t* out) {
  uint32_t full_bytes = N >> 3;
  uint32_t rem_bits = N & 7u;
  uint32_t item = 1u;
  #pragma unroll 1
  for (uint32_t b = 0u; b < full_bytes; ++b) {
    uint32_t bits = ptr[b];
    if (bits != 0xffu) {
      item = 0u;
    }
  }
  if (rem_bits != 0u) {
    uint32_t mask = (1u << rem_bits) - 1u;
    uint32_t bits = ptr[full_bytes];
    if ((bits & mask) != mask) {
      item = 0u;
    }
  }
  out[0] = (uint8_t)item;
}
