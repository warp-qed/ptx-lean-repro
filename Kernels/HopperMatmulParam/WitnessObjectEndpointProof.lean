import Kernels.HopperMatmulParam.WitnessObjectIndexProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixEventId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte) : Nat := by
  classical
  exact if found : ∃ id,(matrixObserved p profile initial a b pre).events[id]?=some event then
    Classical.choose found else 0

theorem matrix_event_id_here
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte)
    (member : event∈(matrixObserved p profile initial a b pre).events)
    (w : ConsistencyWitness) :
    (w.graph (matrixObserved p profile initial a b pre)).event?
      (matrixEventId p profile initial a b pre event)=some event := by
  classical
  have found:=List.mem_iff_getElem?.mp member
  change (matrixObserved p profile initial a b pre).events[
    matrixEventId p profile initial a b pre event]?=some event
  simp only [matrixEventId,dif_pos found]
  exact Classical.choose_spec found

theorem source_object_event_mem_observed
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
    (member : event∈objectEvents (e.execution.finalState thread).events) : event∈e.events := by
  have threadMember:=object_event_subset _ member
  have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,threadMember⟩
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
  exact Or.inl (Or.inl (Or.inr raw))

theorem matrix_entry_object_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte) (member : event∈matrixEntryObjectEvents p (coord p 0)) :
    event∈(matrixObserved p profile initial a b pre).events := by
  apply source_object_event_mem_observed p profile initial
    (matrixObserved p profile initial a b pre) (coord p 0)
  rw [(matrix_object_log_spec p profile initial a b pre (coord p 0)).2.2.2]
  exact List.mem_append_left _ member

def matrixInitEvent (p : Params) (stage : Fin 2) : Event SymbolicByte :=
  ⟨.program ⟨(geometry p).threadId (coord p 0),8+stage.val,0,0⟩,
    .mbarrier ⟨objectAddress p (coord p 0) stage,.relaxed,.cta,.initialize .v0 1⟩⟩

theorem matrix_initializer_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) :
    matrixInitEvent p stage∈(matrixObserved p profile initial a b pre).events := by
  apply matrix_entry_object_event_mem p profile initial a b pre
  simp only [matrixEntryObjectEvents,show producerFlag p (coord p 0)=true from rfl,↓reduceIte]
  apply List.mem_append_left
  have initial : initialObjectEvents p (coord p 0) (fixedEntry p (coord p 0))=
      [matrixInitEvent p 0,matrixInitEvent p 1] := rfl
  rw [initial]
  fin_cases stage <;> simp

def matrixPrefillArrivalEvent (p : Params) (stage : Fin 2) : Event SymbolicByte :=
  expectObjectAt p (coord p 0) stage (13+3*stage.val)

def matrixPrefillCopyEvent (p : Params) (stage role : Fin 2) : Event SymbolicByte :=
  copyObjectEvent p (coord p 0) (14+3*stage.val+role.val) (inputMap p role)
    (objectAddress p (coord p 0) stage)

theorem matrix_prefill_arrival_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) :
    matrixPrefillArrivalEvent p stage∈(matrixObserved p profile initial a b pre).events := by
  apply matrix_entry_object_event_mem p profile initial a b pre
  simp only [matrixEntryObjectEvents,show producerFlag p (coord p 0)=true from rfl,↓reduceIte]
  apply List.mem_append_right
  change matrixPrefillArrivalEvent p stage∈canonicalPrefillObjectEvents p (coord p 0) 13
  fin_cases stage <;> simp [matrixPrefillArrivalEvent,canonicalPrefillObjectEvents]

theorem matrix_prefill_copy_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage role : Fin 2) :
    matrixPrefillCopyEvent p stage role∈(matrixObserved p profile initial a b pre).events := by
  apply matrix_entry_object_event_mem p profile initial a b pre
  simp only [matrixEntryObjectEvents,show producerFlag p (coord p 0)=true from rfl,↓reduceIte]
  apply List.mem_append_right
  change matrixPrefillCopyEvent p stage role∈canonicalPrefillObjectEvents p (coord p 0) 13
  fin_cases stage <;> fin_cases role <;>
    simp [matrixPrefillCopyEvent,canonicalPrefillObjectEvents]

theorem matrix_wait_event_mem
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    matrixWaitEvent p profile initial a b pre thread tile∈
      (matrixObserved p profile initial a b pre).events := by
  apply source_object_event_mem_observed p profile initial
    (matrixObserved p profile initial a b pre) thread
  rw [(matrix_object_log_spec p profile initial a b pre thread).2.2.2]
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨matrixObjectIteration p profile initial a b pre thread tile,List.getElem_mem _,?_⟩
  exact List.mem_cons_self

noncomputable def matrixWaitId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) : Nat :=
  matrixEventId p profile initial a b pre (matrixWaitEvent p profile initial a b pre thread tile)

theorem matrix_wait_id_here
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (w.graph (matrixObserved p profile initial a b pre)).event?
      (matrixWaitId p profile initial a b pre thread tile)=
      some (matrixWaitEvent p profile initial a b pre thread tile) :=
  matrix_event_id_here p profile initial a b pre _
    (matrix_wait_event_mem p profile initial a b pre thread tile) w

#print axioms matrix_initializer_event_mem
#print axioms matrix_prefill_arrival_event_mem
#print axioms matrix_prefill_copy_event_mem
#print axioms matrix_wait_id_here
end HopperMatmulParam.Witness
