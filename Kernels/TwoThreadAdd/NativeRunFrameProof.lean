import Frontend.NativeExecutionFrameRules
import Kernels.TwoThreadAdd.Proof

namespace TwoThreadAdd.Unified.NativeFrame
open PTX.Model

/-- Canonical accesses depend on the original allocation bounds, not on
Oracle correctness. Values remain arbitrary words until the memory axioms. -/
def canonicalData (p : Params) (safe : ∀ buffer, p.base buffer + 8 ≤ 2^64)
    (t : Tid) (left right : Word) : ThreadData :=
  ⟨parameterPointer p 0, parameterPointer p 1, parameterPointer p 2, left, right,
    bufferAccess p .a t left (safe .a), bufferAccess p .b t right (safe .b),
    bufferAccess p .c t (left + right) (safe .c)⟩

/-- Proof-only classification of actual source prefixes. All scalar/pointer
states are existing application states; fault is terminal under either heap.
This datatype does not interpret instructions or filter candidate executions. -/
inductive Prefix (p : Params) (safe : ∀ buffer, p.base buffer + 8 ≤ 2^64) (t : Tid) : MachineState → Prop where
  | initial : Prefix p safe t (state t)
  | paramA : Prefix p safe t (afterA t (parameterPointer p 0))
  | paramB : Prefix p safe t (afterB t (parameterPointer p 0) (parameterPointer p 1))
  | paramC : Prefix p safe t (afterC t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2))
  | tid : Prefix p safe t (afterTid t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2))
  | offset : Prefix p safe t (afterOffset t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2))
  | addressA : Prefix p safe t (afterAddressA t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2))
  | addressB : Prefix p safe t (afterAddressB t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2))
  | addressC : Prefix p safe t (afterAddressC t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2))
  | inputA (left : Word) : Prefix p safe t
      (afterInputA t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) left
        (bufferAccess p .a t left (safe .a)))
  | inputB (left right : Word) : Prefix p safe t
      (afterInputB t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) left right
        (bufferAccess p .a t left (safe .a)) (bufferAccess p .b t right (safe .b)))
  | summed (left right : Word) : Prefix p safe t
      (afterSum t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) left right
        (bufferAccess p .a t left (safe .a)) (bufferAccess p .b t right (safe .b)))
  | stored (left right : Word) : Prefix p safe t
      (afterOutput t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) left right
        (bufferAccess p .a t left (safe .a)) (bufferAccess p .b t right (safe .b))
        (bufferAccess p .c t (left + right) (safe .c)))
  | exited (left right : Word) : Prefix p safe t ((canonicalData p safe t left right).final t)
  | fault (s : MachineState) (reason : MachineFault) (stopped : s.status = .fault reason) : Prefix p safe t s

private theorem tick_load (s : MachineState) (t : Tid) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (index : Nat) (load : ScalarLoad)
    (running : s.status = .running) (pc : s.pc = index)
    (instruction : program[index]? = some ⟨none, .load load⟩) :
    MachineState.tick program geometry (coord t) profile environment oracle s =
      match s.evalLoad geometry (coord t) environment oracle load with
      | .ok next => next | .error reason => {s with status := .fault reason} := by
  subst index
  simp only [MachineState.tick, running, instruction, MachineState.step,
    MachineState.evalOpcode]
  all_goals rfl

private theorem tick_scalar (s next : MachineState) (t : Tid) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (index : Nat) (opcode : ScalarOpcode)
    (running : s.status = .running) (pc : s.pc = index)
    (instruction : program[index]? = some ⟨none, .scalar opcode⟩)
    (result : s.evalScalar geometry (coord t) profile oracle opcode = .ok next) :
    MachineState.tick program geometry (coord t) profile environment oracle s = next := by
  subst index
  simp only [MachineState.tick, running, instruction, MachineState.step,
    MachineState.evalOpcode, result]

private theorem tick_store (s : MachineState) (t : Tid) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (index : Nat) (store : ScalarStore)
    (running : s.status = .running) (pc : s.pc = index)
    (instruction : program[index]? = some ⟨none, .store store⟩) :
    MachineState.tick program geometry (coord t) profile environment oracle s =
      match s.evalStore geometry (coord t) environment store with
      | .ok next => next | .error reason => {s with status := .fault reason} := by
  subst index
  simp only [MachineState.tick, running, instruction, MachineState.step,
    MachineState.evalOpcode]
  all_goals rfl

/-- Classify the ACTUAL read answer. A bad Oracle fails identically; any
well-typed word has a checked access in the original heap. No expected word
or no-new-access premise is given to the Kernel Pre. -/
theorem data_load_cases (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (s : MachineState)
    (t : Tid) (oracle : Oracle) (dst ptr : Register) (buffer : Buffer)
    (pointer : s.memoryPointer geometry (coord t) (dataLoad dst ptr).address =
      .ok (BitVec.ofNat 64 (p.base buffer) + offset t)) :
    (∃ reason, s.evalLoad geometry (coord t) (memory p) oracle (dataLoad dst ptr) = .error reason ∧
      s.evalLoad geometry (coord t) larger oracle (dataLoad dst ptr) = .error reason) ∨
    (∃ value : Word,
      s.evalLoad geometry (coord t) (memory p) oracle (dataLoad dst ptr) =
        .ok (loadResult s t dst value (bufferAccess p buffer t value (pre.noWrap buffer))) ∧
      s.evalLoad geometry (coord t) larger oracle (dataLoad dst ptr) =
        .ok (loadResult s t dst value (bufferAccess p buffer t value (pre.noWrap buffer)))) := by
  let raw := BitVec.ofNat 64 (p.base buffer) + offset t
  cases answer : MachineState.readLoadValue (memory p) (thread t) oracle s.query .global raw (.unsigned .w32) with
  | error reason =>
      left
      have fixedPointer : s.memoryPointer geometry (coord t) ⟨.register ptr, 0⟩ = .ok raw := pointer
      have fixedAnswer : MachineState.readLoadValue (memory p) (geometry.threadId (coord t))
          oracle s.query .global raw (.unsigned .w32) = .error reason := answer
      have old : s.evalLoad geometry (coord t) (memory p) oracle (dataLoad dst ptr) = .error reason := by
        simp only [MachineState.evalLoad, dataLoad, fixedPointer, fixedAnswer, bind, Except.bind]
      refine ⟨reason, old, ?_⟩
      simp only [MachineState.evalLoad, dataLoad, extension.readLoadValue,
        fixedPointer, fixedAnswer, bind, Except.bind]
  | ok value =>
      have typed := MachineState.readLoadValue_typed (memory p) (thread t) oracle s.query .global raw
        (.unsigned .w32) value answer
      obtain ⟨word, rfl⟩ := unsigned32_shape value typed
      have query := MachineState.readLoadValue_oracle_of_nonparam (memory p) (thread t) oracle s.query
        .global raw (.unsigned .w32) (.bits 32 word) (by decide) (by rfl) answer
      have made := buffer_access_valid p initial a b pre buffer t word
      have old := actual_data_load p s t oracle dst ptr raw word _ pointer query made
      exact Or.inr ⟨word, old, extension.evalLoad s _ geometry (coord t) oracle (dataLoad dst ptr) old⟩

/-- Every actual prefix has the same next tick under the larger table.
The reachable-prefix invariant is proved from the source and original Pre;
it is not an assumption on accepted executions or an Oracle restriction. -/
theorem prefix_tick (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (t : Tid) (profile : MachineProfile) (oracle : Oracle)
    (s : MachineState) (known : Prefix p pre.noWrap t s) :
    Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle s) ∧
      MachineState.tick program geometry (coord t) profile (memory p) oracle s =
        MachineState.tick program geometry (coord t) profile larger oracle s := by
  have loadCase (current next : MachineState) (index : Nat) (load : ScalarLoad)
      (running : current.status = .running) (pc : current.pc = index)
      (instruction : program[index]? = some ⟨none, .load load⟩)
      (result : current.evalLoad geometry (coord t) (memory p) oracle load = .ok next)
      (nextKnown : Prefix p pre.noWrap t next) :
      Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle current) ∧
        MachineState.tick program geometry (coord t) profile (memory p) oracle current =
          MachineState.tick program geometry (coord t) profile larger oracle current := by
    rw [tick_load current t profile (memory p) oracle index load running pc instruction,
      tick_load current t profile larger oracle index load running pc instruction,
      result, extension.evalLoad current next geometry (coord t) oracle load result]
    exact ⟨nextKnown, rfl⟩
  have scalarCase (current next : MachineState) (index : Nat) (opcode : ScalarOpcode)
      (running : current.status = .running) (pc : current.pc = index)
      (instruction : program[index]? = some ⟨none, .scalar opcode⟩)
      (result : current.evalScalar geometry (coord t) profile oracle opcode = .ok next)
      (nextKnown : Prefix p pre.noWrap t next) :
      Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle current) ∧
        MachineState.tick program geometry (coord t) profile (memory p) oracle current =
          MachineState.tick program geometry (coord t) profile larger oracle current := by
    rw [tick_scalar current next t profile (memory p) oracle index opcode running pc instruction result,
      tick_scalar current next t profile larger oracle index opcode running pc instruction result]
    exact ⟨nextKnown, rfl⟩
  cases known with
  | initial =>
      exact loadCase (state t) _ 0 (parameterLoad 0 5) rfl rfl rfl
        (actual_parameter_load p (state t) t 0 5 _ oracle rfl) Prefix.paramA
  | paramA =>
      exact loadCase (afterA t (parameterPointer p 0)) _ 1 (parameterLoad 1 6) rfl rfl rfl
        (actual_parameter_load p (afterA t (parameterPointer p 0)) t 1 6 _ oracle rfl) Prefix.paramB
  | paramB =>
      exact loadCase (afterB t (parameterPointer p 0) (parameterPointer p 1)) _ 2 (parameterLoad 2 7) rfl rfl rfl
        (actual_parameter_load p (afterB t (parameterPointer p 0) (parameterPointer p 1)) t 2 7 _ oracle rfl) Prefix.paramC
  | paramC =>
      exact scalarCase (afterC t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)) _ 3 (.move (.unsigned .w32) 0 (.special .tidX)) rfl rfl rfl
        (actual_tid t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) profile oracle) Prefix.tid
  | tid =>
      exact scalarCase (afterTid t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)) _ 4 (.product .wide false .w32 8 (.register 0) (.immediate (.bits 32 4))) rfl rfl rfl
        (actual_offset t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) profile oracle) Prefix.offset
  | offset =>
      exact scalarCase (afterOffset t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)) _ 5 (.integerBinary .add false .w64 9 (.register 5) (.register 8)) rfl rfl rfl
        (actual_address_a t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) profile oracle) Prefix.addressA
  | addressA =>
      exact scalarCase (afterAddressA t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)) _ 6 (.integerBinary .add false .w64 10 (.register 6) (.register 8)) rfl rfl rfl
        (actual_address_b t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) profile oracle) Prefix.addressB
  | addressB =>
      exact scalarCase (afterAddressB t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)) _ 7 (.integerBinary .add false .w64 11 (.register 7) (.register 8)) rfl rfl rfl
        (actual_address_c t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2) profile oracle) Prefix.addressC
  | addressC =>
      let current := afterAddressC t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)
      rcases data_load_cases p initial a b pre larger extension current t oracle 1 9 .a
        (input_a_pointer t _ _ _) with ⟨reason, old, new⟩ | ⟨value, old, new⟩
      · rw [tick_load current t profile (memory p) oracle 8 (dataLoad 1 9) rfl rfl rfl,
          tick_load current t profile larger oracle 8 (dataLoad 1 9) rfl rfl rfl, old, new]
        exact ⟨Prefix.fault _ reason rfl, rfl⟩
      · exact loadCase current _ 8 (dataLoad 1 9) rfl rfl rfl old (Prefix.inputA value)
  | inputA left =>
      let current := afterInputA t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)
        left (bufferAccess p .a t left (pre.noWrap .a))
      rcases data_load_cases p initial a b pre larger extension current t oracle 2 10 .b
        (input_b_pointer t _ _ _ _ _) with ⟨reason, old, new⟩ | ⟨value, old, new⟩
      · rw [tick_load current t profile (memory p) oracle 9 (dataLoad 2 10) rfl rfl rfl,
          tick_load current t profile larger oracle 9 (dataLoad 2 10) rfl rfl rfl, old, new]
        exact ⟨Prefix.fault _ reason rfl, rfl⟩
      · exact loadCase current _ 9 (dataLoad 2 10) rfl rfl rfl old (Prefix.inputB left value)
  | inputB left right =>
      exact scalarCase _ _ 10 (.integerBinary .add false .w32 3 (.register 1) (.register 2)) rfl rfl rfl
        (actual_sum t _ _ _ left right _ _ profile oracle) (Prefix.summed left right)
  | summed left right =>
      let current := afterSum t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)
        left right (bufferAccess p .a t left (pre.noWrap .a)) (bufferAccess p .b t right (pre.noWrap .b))
      let next := afterOutput t (parameterPointer p 0) (parameterPointer p 1) (parameterPointer p 2)
        left right (bufferAccess p .a t left (pre.noWrap .a)) (bufferAccess p .b t right (pre.noWrap .b))
        (bufferAccess p .c t (left + right) (pre.noWrap .c))
      let store : ScalarStore := ⟨.unsigned .w32, .global, ⟨.weak, none, .generic⟩, .register 3, ⟨.register 11, 0⟩⟩
      have old : current.evalStore geometry (coord t) (memory p) store = .ok next :=
        actual_output p t _ _ _ left right _ _ _ (buffer_access_valid p initial a b pre .c t (left + right))
      rw [tick_store current t profile (memory p) oracle 11 store rfl rfl rfl,
        tick_store current t profile larger oracle 11 store rfl rfl rfl,
        old, extension.evalStore current next geometry (coord t) store old]
      exact ⟨Prefix.stored left right, rfl⟩
  | stored left right =>
      exact scalarCase _ _ 12 .exit rfl rfl rfl (by rfl) (Prefix.exited left right)
  | exited left right =>
      rw [MachineState.tick_exited _ _ _ _ (memory p) _ _ rfl,
        MachineState.tick_exited _ _ _ _ larger _ _ rfl]
      exact ⟨Prefix.exited left right, rfl⟩
  | fault current reason stopped =>
      rw [MachineState.tick_fault _ _ _ _ (memory p) _ _ reason stopped,
        MachineState.tick_fault _ _ _ _ larger _ _ reason stopped]
      exact ⟨Prefix.fault _ reason stopped, rfl⟩

/-- All states, all finite step counts and arbitrary Oracle answers agree.
In particular no extra allocation enables a new reachable memory access.
No Complete/Consistent assumption or expected answer is needed. -/
theorem run_eq (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (t : Tid) (profile : MachineProfile) (oracle : Oracle) (steps : Nat) :
    MachineState.run program geometry (coord t) profile (memory p) oracle steps =
      MachineState.run program geometry (coord t) profile larger oracle steps := by
  have preserved : ∀ steps,
      Prefix p pre.noWrap t (MachineState.run program geometry (coord t) profile (memory p) oracle steps) ∧
      MachineState.run program geometry (coord t) profile (memory p) oracle steps =
        MachineState.run program geometry (coord t) profile larger oracle steps := by
    intro steps
    induction steps with
    | zero => exact ⟨Prefix.initial, rfl⟩
    | succ steps ih =>
        change Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle
          (MachineState.run program geometry (coord t) profile (memory p) oracle steps)) ∧ _
        have transition := prefix_tick p initial a b pre larger extension t profile oracle _ ih.1
        constructor
        · exact transition.1
        · change MachineState.tick program geometry (coord t) profile (memory p) oracle
            (MachineState.run program geometry (coord t) profile (memory p) oracle steps) =
            MachineState.tick program geometry (coord t) profile larger oracle
              (MachineState.run program geometry (coord t) profile larger oracle steps)
          rw [← ih.2]
          exact transition.2
  exact (preserved steps).2

/-- The same source program, geometry, profile and I, with the actual checked
larger environment. This is a launch instance of the one common interpreter. -/
def extendedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) : KernelLaunch :=
  { kernel p profile initial with memory := larger }

def originalCandidate {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {larger : MemoryEnvironment} (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    ExecutionCandidate (kernel p profile initial) := ⟨candidate.oracle, candidate.steps⟩

theorem finalState_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger))
    (thread : ThreadCoord geometry) :
    (originalCandidate candidate).finalState thread = candidate.finalState thread := by
  change MachineState.run program geometry thread profile (memory p) (candidate.oracle thread)
      (candidate.steps thread) =
    MachineState.run program geometry thread profile larger (candidate.oracle thread) (candidate.steps thread)
  rw [coord_normal_form thread]
  exact run_eq p initial a b pre larger extension _ profile _ _

theorem complete_iff (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).Complete ↔ candidate.Complete := by
  constructor
  · intro complete thread
    rw [← finalState_eq p profile initial a b pre larger extension candidate thread]
    exact complete thread
  · intro complete thread
    rw [finalState_eq p profile initial a b pre larger extension candidate thread]
    exact complete thread

theorem program_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).events = candidate.events := by
  change geometry.threadCoords.flatMap (fun thread => ((originalCandidate candidate).finalState thread).events) =
    geometry.threadCoords.flatMap (fun thread => (candidate.finalState thread).events)
  congr 1
  funext thread
  exact congrArg MachineState.events (finalState_eq p profile initial a b pre larger extension candidate thread)

/-- Restrict observations to the original allocated global image. Actual
thread execution is retained, not reconstructed from a desired result.
No claim that Consistent transfers is built into this construction. -/
def originalObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (observed : ObservedExecution (extendedKernel p profile initial larger)) :
    ObservedExecution (kernel p profile initial) :=
  ⟨originalCandidate observed.execution, observationDomain p initial a b pre, observed.observed⟩

theorem observe_original_allocated (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (observed : ObservedExecution (extendedKernel p profile initial larger))
    (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (allocated : (memory p).layout ⟨.global device, offset⟩ = some physical) :
    observed.observe physical = (originalObserved p profile initial a b pre larger observed).observe physical := by
  have newRead := observed.observe_allocated device offset physical (extension.layout _ _ allocated)
  have oldRead := (originalObserved p profile initial a b pre larger observed).observe_allocated
    device offset physical allocated
  exact newRead.trans oldRead.symm

/-- The original Post only names original output bytes. Different alias
representatives and additional global observations do not change those bytes.
Consistency of the restricted candidate remains a separate required proof. -/
theorem post_iff (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (observed : ObservedExecution (extendedKernel p profile initial larger)) :
    Post a b observed.observe ↔ Post a b (originalObserved p profile initial a b pre larger observed).observe := by
  have same (t : Tid) (i : Fin 4) := observe_original_allocated p profile initial a b pre larger extension observed
    0 (BitVec.ofNat 64 (p.c + (4 * t.val + i.val))) ⟨2, 4 * t.val + i.val⟩
    (pre_buffer_layout p initial a b pre .c (4 * t.val + i.val) (by have := t.isLt; have := i.isLt; omega))
  constructor
  · intro post t i
    rw [← same t i]
    exact post t i
  · intro post t i
    rw [same t i]
    exact post t i

#print axioms finalState_eq
#print axioms complete_iff
#print axioms program_events_eq
#print axioms observe_original_allocated
#print axioms post_iff
#print axioms prefix_tick
#print axioms run_eq
#print axioms data_load_cases
end TwoThreadAdd.Unified.NativeFrame
