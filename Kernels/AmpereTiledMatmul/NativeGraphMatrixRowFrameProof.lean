import Kernels.AmpereTiledMatmul.NativeCompleteRowFrameProof
import Kernels.AmpereTiledMatmul.GraphMatrixRowProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The original launch with only its actual memory environment extended. -/
noncomputable def extendedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) : KernelLaunch :=
  {kernel p profile initial with memory:=larger}

theorem actual_event_of_ldmatrix (p : Params) (profile : MachineProfile) (initial : InitialMemory) (larger : MemoryEnvironment)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : (w.graph e).ldMatrix? id=some (point,record)) :
    (w.graph e).event? id=some ⟨.program point,.ldMatrix record⟩ := by
  unfold ExecutionGraph.ldMatrix? at found
  cases eventHere : (w.graph e).event? id with
  | none=>simp [eventHere] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

theorem graph_actual_matrix_row (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (divisible : 16∣p.k.toNat) (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (record : LdMatrixRecord)
    (found : (w.graph e).ldMatrix? id=some (point,record)) :
    ∃ thread : ThreadCoord (geometry p),
      point.thread=(geometry p).threadId thread ∧ ActualMatrixRow p thread record := by
  have eventHere:=actual_event_of_ldmatrix p profile initial larger e w id point record found
  let event : Event SymbolicByte:=⟨.program point,.ldMatrix record⟩
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp raw
  have rows:=complete_matrix_rows p larger extension profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread) divisible
  obtain ⟨actual,instruction,origin⟩:=rows event record inThread rfl
  have pointEq : point=⟨(geometry p).threadId thread,instruction,0,0⟩:=EventOrigin.program.inj origin
  exact ⟨thread,congrArg ProgramPoint.thread pointEq,actual⟩

#print axioms graph_actual_matrix_row
end AmpereTiledMatmul.NativeFrame
