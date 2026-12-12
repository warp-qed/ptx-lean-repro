import Kernels.AmpereTiledMatmul.NativeWitnessCopyDataRankFrameProof
import Kernels.AmpereTiledMatmul.WitnessCopyWaitRankProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Existing requiredGroup/firstCommit/commit-before-wait rules, combined
with actual copy-source phase information, put the real data effect before
the wait. No automatic completion edge or scheduler is added. -/
theorem actual_group_completion_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (effect wait : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co sc).groupCompletionOrder effect wait) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) effect<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) wait := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co sc
  change g.groupCompletionOrder effect wait at ordered
  obtain ⟨issue,_,_,_,required,effectOf,_,_,_⟩:=ordered
  obtain ⟨point,record,waitPoint,waitRecord,commit,issued,waited,_,firstCommit,commitBefore,_⟩:=required
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co sc
  have shape:=SourceGraphForms.issue_shape g forms issue point record issued
  obtain ⟨event,issuer,clock,agent,slot,actual,origin,identity⟩:=
    effect_origin_of_issue g issue effect point record issued effectOf
  have oldActual:=(native_event_lookup_iff p profile initial a b pre larger extension domain bytes rf co sc effect event
    (by intro launch address;rw [origin];intro impossible;cases impossible)).mp actual
  obtain ⟨_,_,slice,isB,_,clockEq,_,slotEq⟩:=
    Witness.graph_async_source p profile initial a b pre rf co sc effect event issuer clock agent slot oldActual origin
  have issueClock : point.instruction=clock:=
    congrArg AsyncIdentity.instruction (shape.2.1.symm.trans identity)
  have atCopy : point.instruction=(if isB then 79 else 78)+15*slice.val:=issueClock.trans clockEq
  have issueProgram:=g.async_issue_program_point issue point record issued
  have waitProgram:=g.async_wait_program_point wait waitPoint waitRecord waited
  have issueBefore : g.po issue wait:=g.po_transitive firstCommit.2.1 commitBefore
  obtain ⟨ip,wp,ipHere,wpHere,relation⟩:=issueBefore
  have ipEq : ip=point:=Option.some.inj (ipHere.symm.trans issueProgram)
  have wpEq : wp=waitPoint:=Option.some.inj (wpHere.symm.trans waitProgram)
  rw [ipEq,wpEq] at relation
  have clockLess : point.instruction<waitPoint.instruction:=by
    simp only [ProgramPoint.before] at relation
    rcases relation.2 with less|same
    · exact less
    · have waitAtCopy : waitPoint.instruction=(if isB then 79 else 78)+15*slice.val:=
        same.1.symm.trans atCopy
      have oldWaitProgram : ((Witness.observed p profile initial a b pre).toGraph rf co sc).programPoint wait=some waitPoint:=by
        change ((Witness.observed p profile initial a b pre).events[wait]?).bind Event.programPoint=some waitPoint
        rw [←program_point_lookup_eq p profile initial a b pre larger extension domain bytes wait]
        exact waitProgram
      have waitPhase:=Witness.observed_program_at_copy_clock p profile initial a b pre rf co sc
        wait waitPoint slice isB oldWaitProgram waitAtCopy
      have issuePhase:=shape.2.2.2
      omega
  have rankLess : 16*(clock+1)+slot+1<16*(waitPoint.instruction+1)+waitPoint.phase:=by
    rw [← issueClock]
    omega
  rw [witness_key_asynchronous p e rf co sc effect event issuer clock agent slot actual origin,
    witness_key_program p e rf co sc wait waitPoint waitProgram]
  exact key_block_strict e.events.length effect wait _ _ (event_id_bound g effect event actual) rankLess

#print axioms actual_group_completion_key_forward
end AmpereTiledMatmul.NativeWitness
