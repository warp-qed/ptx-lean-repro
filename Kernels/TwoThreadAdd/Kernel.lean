import Common

namespace TwoThreadAdd
open PTX

-- BEGIN GENERATED PROGRAM
-- PTX SHA256: 641bf81da0d91fd620685923c02a5379dab95a43e17f15be0b37024ec071682e
def program : List Instr := [
  .param 1 .a,
  .param 2 .b,
  .param 3 .c,
  .tid 0,
  .mulWide 4 0 4,
  .addPtr 5 1 4,
  .addPtr 6 2 4,
  .addPtr 7 3 4,
  .load 1 5,
  .load 2 6,
  .addWord 3 1 2,
  .store 7 3,
  .ret
]
-- END GENERATED PROGRAM

/-- Only aligned, disjoint two-element A/B/C allocations are accepted.
Both input arrays are arbitrary 32-bit words; output initialization is arbitrary. -/
structure Pre (p : Params) (initial : Mem) (a b : Tid → Word) : Prop where
  pointerBounds : p.a < 2^64 ∧ p.b < 2^64 ∧ p.c < 2^64
  aligned : ∀ buf t, address p buf t % 4 = 0
  separated : ∀ buf t buf' t', address p buf t = address p buf' t' → buf = buf' ∧ t = t'
  inputA : ∀ t, initial (address p .a t) = a t
  inputB : ∀ t, initial (address p .b t) = b t

def Post (p : Params) (a b : Tid → Word) (final : Mem) : Prop :=
  ∀ t, final (address p .c t) = a t + b t

end TwoThreadAdd
