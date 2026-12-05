import Kernels.AmpereTiledMatmul.MatrixRowCompleteProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_complete_matrix_rows (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    ActualMatrixRows p thread (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>exact consistent_active_complete_matrix_rows p profile initial a b pre e consistent complete w constraints thread active
  | true=>exact consistent_inactive_matrix_rows p profile initial a b pre e consistent complete thread active

theorem actual_event_of_ldmatrix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : (w.graph e).ldMatrix? id=some (point,record)) :
    (w.graph e).event? id=some ⟨.program point,.ldMatrix record⟩ := by
  unfold ExecutionGraph.ldMatrix? at found
  cases eventHere : (w.graph e).event? id with
  | none=>simp [eventHere] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

/-- All row suppliers in the unified graph are actual source-thread records.
The complete active/inactive traces and the real Observer domain are covered. -/
theorem graph_actual_matrix_row (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : (w.graph e).ldMatrix? id=some (point,record)) :
    ∃ thread : ThreadCoord (geometry p),
      point.thread=(geometry p).threadId thread ∧ ActualMatrixRow p thread record := by
  have eventHere:=actual_event_of_ldmatrix p profile initial e w id point record found
  let event : Event SymbolicByte:=⟨.program point,.ldMatrix record⟩
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp raw
  have rows:=consistent_complete_matrix_rows p profile initial a b pre e consistent complete w constraints thread
  obtain ⟨actual,instruction,origin⟩:=rows event record inThread rfl
  have pointEq : point=⟨(geometry p).threadId thread,instruction,0,0⟩:=EventOrigin.program.inj origin
  exact ⟨thread,congrArg ProgramPoint.thread pointEq,actual⟩

#print axioms graph_actual_matrix_row
end AmpereTiledMatmul.Verification
