import Kernels.AmpereTiledMatmul.WitnessCopyPhaseProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Existing requiredGroup/firstCommit/commit-before-wait rules, combined
with actual copy-source phase information, put the real data effect before
the wait. No automatic completion edge or scheduler is added. -/
theorem observed_group_completion_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (effect wait : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).groupCompletionOrder effect wait) :
    witnessEventKey p (observed p profile initial a b pre) effect<
      witnessEventKey p (observed p profile initial a b pre) wait := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co sc
  change g.groupCompletionOrder effect wait at ordered
  obtain ⟨issue,_,_,_,required,effectOf,_,_,_⟩:=ordered
  obtain ⟨point,record,waitPoint,waitRecord,commit,issued,waited,_,firstCommit,commitBefore,_⟩:=required
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre rf co sc
  have shape:=SourceGraphForms.issue_shape g forms issue point record issued
  obtain ⟨event,issuer,clock,agent,slot,actual,origin,identity⟩:=
    effect_origin_of_issue g issue effect point record issued effectOf
  obtain ⟨_,_,slice,isB,_,clockEq,_,slotEq⟩:=
    graph_async_source p profile initial a b pre rf co sc effect event issuer clock agent slot actual origin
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
      have waitPhase:=observed_program_at_copy_clock p profile initial a b pre rf co sc
        wait waitPoint slice isB waitProgram waitAtCopy
      have issuePhase:=shape.2.2.2
      omega
  have rankLess : 16*(clock+1)+slot+1<16*(waitPoint.instruction+1)+waitPoint.phase:=by
    rw [← issueClock]
    omega
  rw [witness_key_asynchronous p e rf co sc effect event issuer clock agent slot actual origin,
    witness_key_program p e rf co sc wait waitPoint waitProgram]
  exact key_block_strict e.events.length effect wait _ _ (event_id_bound g effect event actual) rankLess

theorem observed_copy_step_key_forward (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).copyStepOrder first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  rcases ordered with issue|readWrite|complete
  · exact observed_async_effect_key_forward p profile initial a b pre rf co sc first second issue.1.1
  · exact observed_copy_read_write_key_forward p profile initial a b pre rf co sc first second readWrite
  · exact observed_group_completion_key_forward p profile initial a b pre rf co sc first second complete.1

#print axioms observed_group_completion_key_forward
#print axioms observed_copy_step_key_forward
end AmpereTiledMatmul.Witness
