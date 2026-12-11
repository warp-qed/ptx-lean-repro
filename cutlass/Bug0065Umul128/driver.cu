#include <cstdint>

extern "C" __global__ __launch_bounds__(1)
void umul128_buggy_kernel(const uint64_t* a_ptr, const uint64_t* b_ptr,
                          uint64_t* lo_ptr, uint64_t* hi_ptr) {
  uint64_t a = a_ptr[0];
  uint64_t b = b_ptr[0];
  constexpr uint64_t mask = 0xffffffffULL;
  uint64_t a_lo = a & mask;
  uint64_t a_hi = a >> 32;
  uint64_t b_lo = b & mask;
  uint64_t b_hi = b >> 32;
  uint64_t p_ll = a_lo * b_lo;
  uint64_t p_lh = a_lo * b_hi;
  uint64_t p_hl = a_hi * b_lo;
  uint64_t p_hh = a_hi * b_hi;
  uint64_t p_mid = (p_ll >> 32) + (p_lh & mask) + (p_hl & mask);
  uint64_t r_lo = (p_ll & mask) + (p_mid << 32);
  uint64_t r_hi = (p_lh & mask) + (p_hl & mask) + p_hh;
  lo_ptr[0] = r_lo;
  hi_ptr[0] = r_hi;
}

extern "C" __global__ __launch_bounds__(1)
void umul128_fixed_kernel(const uint64_t* a_ptr, const uint64_t* b_ptr,
                          uint64_t* lo_ptr, uint64_t* hi_ptr) {
  uint64_t a = a_ptr[0];
  uint64_t b = b_ptr[0];
  constexpr uint64_t mask = 0xffffffffULL;
  uint64_t a_lo = a & mask;
  uint64_t a_hi = a >> 32;
  uint64_t b_lo = b & mask;
  uint64_t b_hi = b >> 32;
  uint64_t p_ll = a_lo * b_lo;
  uint64_t p_lh = a_lo * b_hi;
  uint64_t p_hl = a_hi * b_lo;
  uint64_t p_hh = a_hi * b_hi;
  uint64_t mid = (p_ll >> 32) + (p_lh & mask) + (p_hl & mask);
  uint64_t mid_hi = mid << 32;
  asm("" : "+l"(mid_hi));
  uint64_t r_lo = (p_ll & mask) | mid_hi;
  uint64_t r_hi = p_hh + (p_lh >> 32) + (p_hl >> 32) + (mid >> 32);
  lo_ptr[0] = r_lo;
  hi_ptr[0] = r_hi;
}
