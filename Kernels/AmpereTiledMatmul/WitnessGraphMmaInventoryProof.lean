import Kernels.AmpereTiledMatmul.WitnessMmaFinalInventoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Reverse inventory of EVERY actual graph MMA in the constructed complete
execution. There is no Consistent, protocol or noMixed premise. -/
theorem graph_mma_slice (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? id=some (point,record)) :
    ∃ (thread : ThreadCoord (geometry p)) (slice : Nat),
      tileInactive p thread p.m p.n=false ∧ slice<p.k.toNat/16 ∧
      point=⟨(geometry p).threadId thread,85+15*slice,0,0⟩ := by
  let e:=observed p profile initial a b pre
  change (e.toGraph rf co sc).mma16816? id=some (point,record) at found
  let event : Event SymbolicByte:=⟨.program point,.mma16816 record⟩
  have eventHere : (e.toGraph rf co sc).event? id=some event:=by
    unfold ExecutionGraph.mma16816? at found
    cases actual : (e.toGraph rf co sc).event? id with
    | none=>simp only [actual] at found;cases found
    | some item=>
      rcases item with ⟨origin,kind⟩
      cases origin <;> cases kind <;> simp_all [event,e]
  have observedEvent : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observedEvent rfl
  obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp raw
  cases active : tileInactive p thread p.m p.n with
  | true=>
    have none:=inactive_final_no_mma p profile thread defaultTail active
    have member : event∈(runState p profile thread defaultTail 21).events:=by
      simpa only [e,observed,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,
        execution,kernel,active,Bool.true_eq_false,↓reduceDIte,↓reduceIte,runState] using inThread
    exact False.elim (none event record member rfl)
  | false=>
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    have inventory:=actual_final_mma_points p profile c defaultTail
    have member : event∈(runState p profile thread (chosenOracle p c defaultTail) (96+15*(p.k.toNat/16))).events:=by
      simpa only [e,observed,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,
        execution,kernel,active,Bool.false_eq_true,↓reduceDIte,↓reduceIte,c,runState] using inThread
    obtain ⟨slice,bound,pointEq⟩:=inventory event point record member rfl rfl
    have clock : 75+15*slice+10=85+15*slice:=by omega
    exact ⟨thread,slice,active,bound,by simpa only [clock] using pointEq⟩

#print axioms graph_mma_slice
end AmpereTiledMatmul.Witness
