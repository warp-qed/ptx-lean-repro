import Std

namespace PTX

abbrev Word := BitVec 32
abbrev Tid := Fin 2
abbrev Mem := Nat → Word
abbrev Oracle := Nat → Word

inductive Buffer where
  | a | b | c
  deriving DecidableEq, Repr

structure Params where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr

def Params.base (p : Params) : Buffer → Nat
  | .a => p.a | .b => p.b | .c => p.c

def address (p : Params) (buf : Buffer) (t : Tid) : Nat :=
  (p.base buf + 4 * t.val) % (2^64)

inductive Instr where
  | param (dst : Nat) (buffer : Buffer)
  | tid (dst : Nat)
  | mulWide (dst src scale : Nat)
  | addPtr (dst lhs rhs : Nat)
  | load (dst ptr : Nat)
  | addWord (dst lhs rhs : Nat)
  | store (ptr src : Nat)
  | ret
  deriving DecidableEq, Repr

inductive Event where
  | read (addr : Nat) (value : Word)
  | write (addr : Nat) (value : Word)
  deriving DecidableEq, Repr

structure State where
  pc : Nat := 0
  words : Nat → Word := fun _ => 0
  ptrs : Nat → Nat := fun _ => 0
  query : Nat := 0
  exited : Bool := false
  events : List Event := []

def put {α : Type} (regs : Nat → α) (dst : Nat) (v : α) : Nat → α :=
  fun r => if r = dst then v else regs r

end PTX
