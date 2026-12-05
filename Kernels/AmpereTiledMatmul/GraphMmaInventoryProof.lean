import Kernels.AmpereTiledMatmul.MmaCompleteInventoryProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem actual_event_of_mma (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : (w.graph e).mma16816? id=some (point,record)) :
    (w.graph e).event? id=some ⟨.program point,.mma16816 record⟩ := by
  unfold ExecutionGraph.mma16816? at found
  cases eventHere : (w.graph e).event? id with
  | none=>simp [eventHere] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

/-- Every MMA in the actual unified graph belongs to exactly the real source
K-slice instruction of an active thread; no extra terminal/Observer MMA is
admitted by this inventory. -/
theorem graph_actual_mma_slice (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : (w.graph e).mma16816? id=some (point,record)) :
    ∃ (thread : ThreadCoord (geometry p)) (slice : Nat),
      tileInactive p thread p.m p.n=false ∧ slice<p.k.toNat/16 ∧
      point=⟨(geometry p).threadId thread,85+15*slice,0,0⟩ := by
  have eventHere:=actual_event_of_mma p profile initial e w id point record found
  let event : Event SymbolicByte:=⟨.program point,.mma16816 record⟩
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp raw
  cases active : tileInactive p thread p.m p.n with
  | true=>
    have none:=consistent_inactive_no_mma p profile initial a b pre e consistent complete thread active
    exact False.elim (none event record inThread rfl)
  | false=>
    have inventory:=consistent_active_complete_mma_points p profile initial a b pre e consistent complete w constraints thread active
    obtain ⟨slice,bound,pointEq⟩:=inventory event point record inThread rfl rfl
    have clock : 75+15*slice+10=85+15*slice:=by omega
    exact ⟨thread,slice,active,bound,by simpa only [clock] using pointEq⟩

#print axioms graph_actual_mma_slice
end AmpereTiledMatmul.Verification
