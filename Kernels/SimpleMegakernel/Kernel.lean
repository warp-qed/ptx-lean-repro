import Common

namespace SimpleMegakernel
open PTX

abbrev Word := BitVec 32
/-- One thread in each of two CTAs; this identifier distinguishes the CTAs. -/
abbrev Tid := Fin 2
abbrev Mem := Nat → Word
abbrev Oracle := Nat → Word

inductive Cell where
  | counter | x | y
  deriving DecidableEq, Repr

structure Params where
  counter : Nat
  x : Nat
  y : Nat

def Params.base (p : Params) : Cell → Nat
  | .counter => p.counter | .x => p.x | .y => p.y

inductive Instr where
  | param (dst : Nat) (cell : Cell)
  | atomicAdd (dst ptr imm : Nat)
  | setEq (dst src imm : Nat)
  | branch (pred : Option Nat) (target : Nat)
  | mov (dst imm : Nat)
  | store (ptr src : Nat)
  | ret
  deriving DecidableEq, Repr

inductive Event where
  | rmw (addr : Nat) (readValue writeValue : Word)
  | store (addr : Nat) (value : Word)
  deriving DecidableEq, Repr

structure State where
  pc : Nat := 0
  words : Nat → Word := fun _ => 0
  ptrs : Nat → Nat := fun _ => 0
  preds : Nat → Bool := fun _ => false
  query : Nat := 0
  exited : Bool := false
  events : List Event := []

def step (p : Params) (o : Oracle) (s : State) (i : Instr) : State :=
  if s.exited then s else
  let next := { s with pc := s.pc + 1 }
  match i with
  | .param d cell => { next with ptrs := put s.ptrs d (p.base cell) }
  | .atomicAdd d ptr imm => { next with
      words := put s.words d (o s.query)
      query := s.query + 1
      events := s.events ++ [.rmw (s.ptrs ptr) (o s.query)
        (o s.query + BitVec.ofNat 32 imm)] }
  | .setEq d src imm =>
      { next with preds := put s.preds d (decide (s.words src = BitVec.ofNat 32 imm)) }
  | .branch pred target =>
      if pred.all (fun r => s.preds r) then { next with pc := target } else next
  | .mov d imm => { next with words := put s.words d (BitVec.ofNat 32 imm) }
  | .store ptr src => { next with events := s.events ++ [.store (s.ptrs ptr) (s.words src)] }
  | .ret => { next with exited := true }

-- BEGIN GENERATED PROGRAM
def program : List Instr := [
  .param 0 .counter,
  .param 1 .x,
  .param 2 .y,
  .atomicAdd 0 0 1,
  .setEq 0 0 0,
  .branch (some 0) 9,
  .setEq 1 0 1,
  .branch (some 1) 12,
  .branch none 14,
  .mov 1 1,
  .store 1 1,
  .branch none 14,
  .mov 2 2,
  .store 2 2,
  .ret
]
-- END GENERATED PROGRAM

def tick (p : Params) (o : Oracle) (s : State) : State :=
  if s.exited then s else
  match program[s.pc]? with
  | none => s
  | some i => step p o s i

def run (p : Params) (o : Oracle) : Nat → State
  | 0 => {}
  | n+1 => tick p o (run p o n)

structure Execution where
  oracle : Tid → Oracle
  steps : Tid → Fin 16
  observed : Mem

def history (p : Params) (e : Execution) (t : Tid) : State :=
  run p (e.oracle t) (e.steps t).val

def allEvents (p : Params) (e : Execution) : List Event :=
  (history p e 0).events ++ (history p e 1).events

def Complete (p : Params) (e : Execution) : Prop :=
  ∀ t, (history p e t).exited = true

def ticket (e : Execution) (t : Tid) : Word := e.oracle t 0

def observe (e : Execution) : Mem := e.observed

/-- Strict coherence order on the two RMW modifications, parameterized by
which CTA's modification is first. Initialization precedes both. -/
def Before (first src dst : Tid) : Prop := src = first ∧ dst ≠ first

/-- SC-per-location projection: an RMW cannot read itself or a future write. -/
def Earlier (first : Tid) (source : Option Tid) (dst : Tid) : Prop :=
  match source with
  | none => True
  | some src => Before first src dst

/-- RMW atomicity projection: no modification can be skipped between the
chosen reads-from source and the current RMW's write. -/
def NoSkipped (first : Tid) (source : Option Tid) (dst : Tid) : Prop :=
  ∀ mid, Before first mid dst →
    match source with
    | none => False
    | some src => ¬ Before first src mid

def AtomicValueAgreement (p : Params) (initial : Mem) (e : Execution)
    (rf : Tid → Option Tid) : Prop :=
  ∀ t r w, Event.rmw p.counter r w ∈ (history p e t).events →
    match rf t with
    | none => r = initial p.counter
    | some src => ∃ old, Event.rmw p.counter old r ∈ (history p e src).events

def AtomicOrderOK (p : Params) (e : Execution)
    (first : Tid) (rf : Tid → Option Tid) : Prop :=
  ∀ t r w, Event.rmw p.counter r w ∈ (history p e t).events →
    Earlier first (rf t) t ∧ NoSkipped first (rf t) t

def WriteAt (events : List Event) (addr : Nat) (v : Word) : Prop :=
  Event.store addr v ∈ events ∨ ∃ r, Event.rmw addr r v ∈ events

/-- API-synchronized observation: unique written values and untouched cells.
Conflicting values are not constrained by this clause. -/
def OutputObservation (initial observed : Mem) (events : List Event) : Prop :=
  (∀ addr v, WriteAt events addr v →
    (∀ w, WriteAt events addr w → w = v) → observed addr = v) ∧
  (∀ addr, (∀ v, ¬ WriteAt events addr v) → observed addr = initial addr)

/-- API causality projection for the counter: observe its coherence-last RMW.
This constrains observation of event values, never an expected constant. -/
def CounterObservation (p : Params) (e : Execution) (first : Tid) : Prop :=
  ∀ t r w, Event.rmw p.counter r w ∈ (history p e t).events →
    (∀ src old new, Event.rmw p.counter old new ∈ (history p e src).events →
      ¬ Before first t src) →
    e.observed p.counter = w

/-- A cell-level fragment for this kernel, not the full bytewise PTX model. -/
def Consistent (p : Params) (initial : Mem) (e : Execution) : Prop :=
  ∃ first : Tid, ∃ rf : Tid → Option Tid,
    AtomicOrderOK p e first rf ∧
    AtomicValueAgreement p initial e rf ∧
    CounterObservation p e first ∧
    OutputObservation initial e.observed (allEvents p e)

structure Pre (p : Params) (initial : Mem) : Prop where
  bounded : ∀ cell, p.base cell < 2^64
  aligned : ∀ cell, p.base cell % 4 = 0
  separated : ∀ c d, p.base c = p.base d → c = d
  counter_zero : initial p.counter = 0

def Post (p : Params) (final : Mem) : Prop :=
  final p.x = 1 ∧ final p.y = 2 ∧ final p.counter = 2

end SimpleMegakernel
