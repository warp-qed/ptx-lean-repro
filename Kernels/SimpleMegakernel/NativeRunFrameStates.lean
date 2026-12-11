import Frontend.NativeAtomicFrameRules
import Kernels.SimpleMegakernel.Proof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

abbrev pointerA (p : Params) := parameterPointer p 0
abbrev pointerB (p : Params) := parameterPointer p 1
abbrev pointerC (p : Params) := parameterPointer p 2
abbrev counterRead (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (ticket : Word) :=
  cellAccess p .counter ticket (safe .counter)
abbrev counterWrite (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (ticket : Word) :=
  cellAccess p .counter (ticket+1) (safe .counter)
abbrev atomicState (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) (ticket : Word) :=
  afterAtomic t (pointerA p) (pointerB p) (pointerC p) ticket (counterRead p safe ticket) (counterWrite p safe ticket)
abbrev zeroTestState (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) (ticket : Word) :=
  afterZeroTest t (pointerA p) (pointerB p) (pointerC p) ticket (counterRead p safe ticket) (counterWrite p safe ticket)
abbrev zeroFallState (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) (ticket : Word) :=
  afterZeroFallthrough t (pointerA p) (pointerB p) (pointerC p) ticket (counterRead p safe ticket) (counterWrite p safe ticket)
abbrev oneTestState (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) (ticket : Word) :=
  afterOneTest t (pointerA p) (pointerB p) (pointerC p) ticket (counterRead p safe ticket) (counterWrite p safe ticket)
abbrev oneFallState (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) (ticket : Word) :=
  afterOneFallthrough t (pointerA p) (pointerB p) (pointerC p) ticket (counterRead p safe ticket) (counterWrite p safe ticket)
abbrev beforeX (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) :=
  beforeJobX t (pointerA p) (pointerB p) (pointerC p) 0 (counterRead p safe 0) (counterWrite p safe 0)
abbrev beforeY (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) :=
  beforeJobY t (pointerA p) (pointerB p) (pointerC p) 1 (counterRead p safe 1) (counterWrite p safe 1)
abbrev storedX (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) :=
  afterXStore t (pointerA p) (pointerB p) (pointerC p) 0 (counterRead p safe 0) (counterWrite p safe 0)
    (cellAccess p .x 1 (safe .x))
abbrev storedY (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) :=
  afterYStore t (pointerA p) (pointerB p) (pointerC p) 1 (counterRead p safe 1) (counterWrite p safe 1)
    (cellAccess p .y 2 (safe .y))
abbrev jumpedX (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) :=
  afterXJump t (pointerA p) (pointerB p) (pointerC p) 0 (counterRead p safe 0) (counterWrite p safe 0)
    (cellAccess p .x 1 (safe .x))
abbrev noJobExit (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) (ticket : Word) :=
  beforeNoJobExit t (pointerA p) (pointerB p) (pointerC p) ticket (counterRead p safe ticket) (counterWrite p safe ticket)

/-- Proof-side classification of the existing states of the actual program.
The arbitrary ticket is NOT constrained to the consistent outcomes 0/1. -/
inductive Prefix (p : Params) (safe : ∀ cell,p.base cell+4≤2^64) (t : Tid) : MachineState → Prop
  | initial : Prefix p safe t (state t)
  | paramA : Prefix p safe t (afterA t (pointerA p))
  | paramB : Prefix p safe t (afterB t (pointerA p) (pointerB p))
  | paramC : Prefix p safe t (afterC t (pointerA p) (pointerB p) (pointerC p))
  | atomic (ticket : Word) : Prefix p safe t (atomicState p safe t ticket)
  | zeroTest (ticket : Word) : Prefix p safe t (zeroTestState p safe t ticket)
  | zeroTaken : Prefix p safe t { (zeroTestState p safe t 0).advance with pc:=9 }
  | jobX : Prefix p safe t (beforeX p safe t)
  | outputX : Prefix p safe t (storedX p safe t)
  | jumpX : Prefix p safe t (jumpedX p safe t)
  | zeroFall (ticket : Word) (nonzero : ticket≠0) : Prefix p safe t (zeroFallState p safe t ticket)
  | oneTest (ticket : Word) (nonzero : ticket≠0) : Prefix p safe t (oneTestState p safe t ticket)
  | oneTaken : Prefix p safe t { (oneTestState p safe t 1).advance with pc:=12 }
  | jobY : Prefix p safe t (beforeY p safe t)
  | outputY : Prefix p safe t (storedY p safe t)
  | oneFall (ticket : Word) (nonzero : ticket≠0) (notOne : ticket≠1) : Prefix p safe t (oneFallState p safe t ticket)
  | noJob (ticket : Word) (nonzero : ticket≠0) (notOne : ticket≠1) : Prefix p safe t (noJobExit p safe t ticket)
  | exited (s : MachineState) (stopped : s.status=.exited) : Prefix p safe t s
  | fault (s : MachineState) (reason : MachineFault) (stopped : s.status=.fault reason) : Prefix p safe t s

/-- Classify the real old-value query. Every well-typed 32-bit ticket has
both checked counter facets; all other Oracle answers fail identically. -/
theorem atomic_cases (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (s : MachineState) (t : Tid) (oracle : Oracle)
    (pointer : s.memoryPointer geometry (coord t) atomicAdd.address=.ok (pointerA p)) :
    (∃ reason,s.evalAtomic geometry (coord t) (memory p) oracle atomicAdd=.error reason ∧
      s.evalAtomic geometry (coord t) larger oracle atomicAdd=.error reason) ∨
    (∃ ticket : Word,s.evalAtomic geometry (coord t) (memory p) oracle atomicAdd=
        .ok (atomicResult s t ticket (counterRead p pre.noWrap ticket) (counterWrite p pre.noWrap ticket)) ∧
      s.evalAtomic geometry (coord t) larger oracle atomicAdd=
        .ok (atomicResult s t ticket (counterRead p pre.noWrap ticket) (counterWrite p pre.noWrap ticket))) := by
  cases answer : (MachineState.readOracle oracle s.query >>= MachineState.requireType atomicAdd.type).mapError
      (fun _ => MachineFault.oracleType) with
  | error reason =>
      simp only [bind,Except.bind] at answer
      left
      exact ⟨reason,
        by simp only [MachineState.evalAtomic,pointer,bind,Except.bind,answer],
        by simp only [MachineState.evalAtomic,pointer,bind,Except.bind,answer]⟩
  | ok value =>
      have typed := MachineState.typed_oracle_value_sound oracle s.query atomicAdd.type value answer
      obtain ⟨ticket,rfl⟩ := unsigned32_shape value typed.2
      have read := cell_access_valid p initial pre .counter t ticket
      have write := cell_access_valid p initial pre .counter t (ticket+1)
      have old := actual_atomic_add p s t oracle (pointerA p) ticket _ _ pointer typed.1 read write
      exact Or.inr ⟨ticket,old,extension.evalAtomic s _ geometry (coord t) oracle atomicAdd old⟩

#print axioms atomic_cases
end SimpleMegakernel.Unified.NativeFrame
