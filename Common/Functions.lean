import Std

namespace PTX

/-- Functional update, independent of any kernel, value type, or launch shape. -/
def put {α : Type} (regs : Nat → α) (dst : Nat) (v : α) : Nat → α :=
  fun reg => if reg = dst then v else regs reg

end PTX
