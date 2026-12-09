import Mathlib.Tactic.FailIfNoProgress
import Common.PTX.Semantics.VectorMemory

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem vector_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩
private theorem vector_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f)=.error fault := rfl
private theorem vector_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

/-- Simultaneous vector writeback changes registers only. The sources of a
store are evaluated in the incoming state, before any output register write. -/
theorem vector_writeRegisters_frame (s : MachineState) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destinations values).pc=s.pc ∧
    (s.writeRegisters n destinations values).instruction=s.instruction ∧
    (s.writeRegisters n destinations values).status=s.status ∧
    (s.writeRegisters n destinations values).events=s.events := by
  unfold writeRegisters
  generalize List.finRange n=indices
  induction indices generalizing s with
  | nil=>exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i rest ih=>
    simpa only [List.foldl_cons,MachineState.write] using
      ih (s.write (destinations i) (values i))


private theorem vector_writeRegisters_pc (s : MachineState) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destinations values).pc=s.pc :=
  (vector_writeRegisters_frame s n destinations values).1
private theorem vector_writeRegisters_instruction (s : MachineState) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destinations values).instruction=s.instruction :=
  (vector_writeRegisters_frame s n destinations values).2.1
private theorem vector_writeRegisters_status (s : MachineState) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destinations values).status=s.status :=
  (vector_writeRegisters_frame s n destinations values).2.2.1
private theorem vector_writeRegisters_events (s : MachineState) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeRegisters n destinations values).events=s.events :=
  (vector_writeRegisters_frame s n destinations values).2.2.2

/-- Typed memory-register writeback preserves the same control/event frame. -/
theorem vector_writeMemoryRegisters_frame (s : MachineState) (type : ScalarType) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeMemoryRegisters type n destinations values).pc=s.pc ∧
    (s.writeMemoryRegisters type n destinations values).instruction=s.instruction ∧
    (s.writeMemoryRegisters type n destinations values).status=s.status ∧
    (s.writeMemoryRegisters type n destinations values).events=s.events := by
  unfold writeMemoryRegisters
  generalize List.finRange n=indices
  induction indices generalizing s with
  | nil=>exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i rest ih=>
    simpa only [List.foldl_cons,writeMemoryValue_pc,writeMemoryValue_instruction,
      writeMemoryValue_status,writeMemoryValue_events] using
      ih (s.writeMemoryValue type (destinations i) (values i))

@[simp] theorem vector_writeMemoryRegisters_pc (s : MachineState) (type : ScalarType) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeMemoryRegisters type n destinations values).pc=s.pc :=
  (vector_writeMemoryRegisters_frame s type n destinations values).1
@[simp] theorem vector_writeMemoryRegisters_instruction (s : MachineState) (type : ScalarType) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeMemoryRegisters type n destinations values).instruction=s.instruction :=
  (vector_writeMemoryRegisters_frame s type n destinations values).2.1
@[simp] theorem vector_writeMemoryRegisters_status (s : MachineState) (type : ScalarType) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeMemoryRegisters type n destinations values).status=s.status :=
  (vector_writeMemoryRegisters_frame s type n destinations values).2.2.1
@[simp] theorem vector_writeMemoryRegisters_events (s : MachineState) (type : ScalarType) (n : Nat)
    (destinations : Fin n → Register) (values : Fin n → Scalar) :
    (s.writeMemoryRegisters type n destinations values).events=s.events :=
  (vector_writeMemoryRegisters_frame s type n destinations values).2.2.2

theorem evalVectorLoad_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (h : s.evalVectorLoad geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ ∃ tail,next.events=s.events++tail := by
  classical
  unfold evalVectorLoad at h
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [vector_error_bind,vector_throw] at h
    | obtain ⟨value,hvalue,h⟩:=vector_bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    · simp only [advance,vector_writeMemoryRegisters_pc]
    · simp only [advance,vector_writeMemoryRegisters_instruction]
    · simp only [advance,vector_writeMemoryRegisters_status]
    · simp only [advance,vector_writeMemoryRegisters_events]
      exact ⟨_,rfl⟩

theorem evalVectorStore_frame (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (h : s.evalVectorStore geometry thread environment oracle spec=.ok next) :
    next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.status=s.status ∧ ∃ tail,next.events=s.events++tail := by
  classical
  unfold evalVectorStore at h
  repeat' first
    | contradiction
    | obtain ⟨value,hvalue,h⟩:=vector_bind_success _ _ _ h
    | split at h
    | fail_if_no_progress simp only [vector_error_bind,vector_throw] at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals exact ⟨rfl,rfl,rfl,⟨_,rfl⟩⟩


/-- A successful ordinary vector store emits exactly one scalar event for
each component. Its phase comes from the selected permutation, not list order. -/
theorem evalVectorStore_event_decomposition (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorStore) (h : s.evalVectorStore geometry thread environment oracle spec=.ok next) :
    ∃ order : EventOrder spec.count.lanes,
      readEventOrder oracle s.query spec.count.lanes=.ok order ∧
      ∃ accesses : Fin spec.count.lanes → MemoryAccess SymbolicByte,
        next.events=s.events++(List.finRange spec.count.lanes).map (fun i=>
          ⟨.program ⟨geometry.threadId thread,s.instruction,i.val,(order.rank i).val⟩,
            .memory ⟨.gpuThread (geometry.threadId thread),.store,spec.attributes,
              none,some (accesses i)⟩⟩) := by
  classical
  unfold evalVectorStore at h
  repeat' first
    | contradiction
    | obtain ⟨value,hvalue,h⟩:=vector_bind_success _ _ _ h
    | split at h
    | fail_if_no_progress simp only [vector_error_bind,vector_throw] at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals refine ⟨_,?_,_,rfl⟩
  all_goals assumption

/-- Vector load events have scalar footprints and preserve the same selected
component permutation, including for direct immutable parameter values. -/
theorem evalVectorLoad_event_decomposition (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : VectorLoad) (h : s.evalVectorLoad geometry thread environment oracle spec=.ok next) :
    ∃ order : EventOrder spec.count.lanes,
      readEventOrder oracle s.query spec.count.lanes=.ok order ∧
      ∃ accesses : Fin spec.count.lanes → MemoryAccess SymbolicByte,
        next.events=s.events++(List.finRange spec.count.lanes).map (fun i=>
          ⟨.program ⟨geometry.threadId thread,s.instruction,i.val,(order.rank i).val⟩,
            .memory ⟨.gpuThread (geometry.threadId thread),.load,spec.attributes,
              some (accesses i),none⟩⟩) := by
  classical
  unfold evalVectorLoad at h
  repeat' first
    | contradiction
    | fail_if_no_progress simp only [vector_error_bind,vector_throw] at h
    | obtain ⟨value,hvalue,h⟩:=vector_bind_success _ _ _ h
    | split at h
  all_goals simp only [pure,Except.pure,Except.ok.injEq] at h
  all_goals subst next
  all_goals simp only [advance,vector_writeMemoryRegisters_events]
  all_goals refine ⟨_,?_,_,rfl⟩
  all_goals assumption

#print axioms evalVectorStore_event_decomposition
#print axioms evalVectorLoad_event_decomposition

#print axioms vector_writeRegisters_frame
#print axioms evalVectorLoad_frame
#print axioms evalVectorStore_frame
end PTX.Model.MachineState
