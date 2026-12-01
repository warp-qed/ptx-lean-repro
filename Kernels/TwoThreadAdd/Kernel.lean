import Common

namespace TwoThreadAdd
open PTX

-- This entire u32, two-thread model belongs to this kernel example.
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

-- Straight-line instruction semantics for this fragment
/-- Straight-line fragment only; exit prevents later instructions from executing. -/
def step (p : Params) (t : Tid) (o : Oracle) (s : State) (i : Instr) : State :=
  if s.exited then s else
  let s' := { s with pc := s.pc + 1 }
  match i with
  | .param d b => { s' with ptrs := put s.ptrs d (p.base b) }
  | .tid d => { s' with words := put s.words d (BitVec.ofNat 32 t.val) }
  | .mulWide d r k => { s' with ptrs := put s.ptrs d ((s.words r).toNat * k) }
  | .addPtr d a b => { s' with ptrs := put s.ptrs d ((s.ptrs a + s.ptrs b) % 2^64) }
  | .load d a => { s' with
      words := put s.words d (o s.query)
      query := s.query + 1
      events := s.events ++ [.read (s.ptrs a) (o s.query)] }
  | .addWord d a b => { s' with words := put s.words d (s.words a + s.words b) }
  | .store a r => { s' with events := s.events ++ [.write (s.ptrs a) (s.words r)] }
  | .ret => { s' with exited := true }

def run (program : List Instr) (p : Params) (t : Tid) (o : Oracle) (n : Nat) : State :=
  (program.take n).foldl (step p t o) {}

-- Fragment-specific memory and observation constraints
/-- An input read can see initialization or an in-execution write at its address.
This intentionally admits future writes: a conservative fragment, not full PTX. -/
def ReadSource (initial : Mem) (writes : List Event) (a : Nat) (v : Word) : Prop :=
  v = initial a ∨ Event.write a v ∈ writes

/-- A synchronized final observer sees a unique value written to an address.
If there is no write, the observer preserves initialization. Conflicting writes
are deliberately unconstrained here; kernel proofs must establish uniqueness. -/
def ObserverOK (initial observed : Mem) (writes : List Event) : Prop :=
  (∀ a v, Event.write a v ∈ writes →
    (∀ w, Event.write a w ∈ writes → w = v) → observed a = v) ∧
  (∀ a, (∀ v, Event.write a v ∉ writes) → observed a = initial a)

-- Two-thread candidate execution
/-- Finite prefixes, normalized to at most the program length. Extra steps after
exit do not change this straight-line fragment's state or event history. -/
structure Execution (program : List Instr) where
  oracle : Tid → Oracle
  steps : Tid → Fin (program.length + 1)
  observed : Mem

def history (program : List Instr) (p : Params) (e : Execution program) (t : Tid) : State :=
  run program p t (e.oracle t) (e.steps t).val

def allEvents (program : List Instr) (p : Params) (e : Execution program) : List Event :=
  (history program p e 0).events ++ (history program p e 1).events

def Complete (program : List Instr) (p : Params) (e : Execution program) : Prop :=
  ∀ t, (history program p e t).exited = true

def Consistent (program : List Instr) (p : Params) (initial : Mem)
    (e : Execution program) : Prop :=
  (∀ a v, Event.read a v ∈ allEvents program p e →
      ReadSource initial (allEvents program p e) a v) ∧
  ObserverOK initial e.observed (allEvents program p e)

-- Final memory projection
def observe {program : List Instr} (e : Execution program) : Mem := e.observed

-- Program and specification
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
