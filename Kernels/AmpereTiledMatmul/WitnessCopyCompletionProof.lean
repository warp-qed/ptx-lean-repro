import Kernels.AmpereTiledMatmul.WitnessWriteGraphProof
import Kernels.AmpereTiledMatmul.CopyIdentityCompletionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Reuse the original actual-copy completion derivation with positive
history/termination and independently proved identity uniqueness. -/
theorem actual_classified_copy_completed (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (w : ConsistencyWitness)
    (slice : Fin (p.k.toNat/16)) (isB : Bool) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph (observed p profile c.initial c.a c.b c.pre)).event? id=some event)
    (classified : SharedCopyWriteAt p c.thread isB
      ((if isB then 79 else 78)+15*slice.val) event access) :
    ∃ wait,(w.graph (observed p profile c.initial c.a c.b c.pre)).copyGroupCompletionOrder id wait ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre)).asyncWait? wait=some
        (⟨(geometry p).threadId c.thread,81+15*slice.val,0,0⟩,⟨.copy,0,.full⟩) := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  obtain ⟨state,reached,boundary⟩:=actual_k_history p profile c defaultTail slice.val (Nat.le_of_lt slice.isLt)
  have actualReached : runState p profile c.thread (e.execution.oracle c.thread) (75+15*slice.val)=state:=by
    rw [observed_active_oracle p profile c];exact reached
  obtain ⟨writeA,writeB,effectA,effectB,wait,actualA,actualB,completedA,completedB,waited⟩:=
    actual_iteration_copy_completion p profile c.initial e (kernel_admitted p profile c.initial c.a c.b c.pre)
      (observed_complete p profile c.initial c.a c.b c.pre) w c.thread (75+15*slice.val) (inputs p)
      _ _ _ _ state actualReached boundary.pc boundary.status boundary.registers
      (loop_active_before_tiles p.k slice.val slice.isLt)
  have clockA : state.instruction+2=78+15*slice.val:=by rw [boundary.clock];omega
  have clockB : state.instruction+3=79+15*slice.val:=by rw [boundary.clock];omega
  have clockWait : state.instruction+5=81+15*slice.val:=by rw [boundary.clock];omega
  rw [clockA] at actualA
  rw [clockB] at actualB
  rw [clockWait] at waited
  have unique : g.uniqueAsyncOrigins:=
    observed_async_origins p profile c.initial c.a c.b c.pre w.rf w.co w.sc
  cases isB with
  | false=>
    have origin : event.origin=.asynchronous ((geometry p).threadId c.thread) (78+15*slice.val) 0 1:=classified.1
    have same : id=effectA:=g.async_origin_identity_is_unique unique
      id effectA event _ ((geometry p).threadId c.thread) (78+15*slice.val) 0 1
      found actualA origin rfl
    exact ⟨wait,by simpa only [same] using completedA,waited⟩
  | true=>
    have origin : event.origin=.asynchronous ((geometry p).threadId c.thread) (79+15*slice.val) 0 1:=classified.1
    have same : id=effectB:=g.async_origin_identity_is_unique unique
      id effectB event _ ((geometry p).threadId c.thread) (79+15*slice.val) 0 1
      found actualB origin rfl
    exact ⟨wait,by simpa only [same] using completedB,waited⟩

/-- A lane's real buffer writes in successive slices are ordered by its
actual wait and later issue. No new completion or dense matching axiom. -/
theorem same_thread_copy_writes_base (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (w : ConsistencyWitness)
    (firstSlice secondSlice : Fin (p.k.toNat/16)) (earlier : firstSlice.val<secondSlice.val)
    (firstB secondB : Bool) (first second : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph (observed p profile c.initial c.a c.b c.pre)).event? first=some firstEvent)
    (secondHere : (w.graph (observed p profile c.initial c.a c.b c.pre)).event? second=some secondEvent)
    (firstClass : SharedCopyWriteAt p c.thread firstB
      ((if firstB then 79 else 78)+15*firstSlice.val) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p c.thread secondB
      ((if secondB then 79 else 78)+15*secondSlice.val) secondEvent secondAccess) :
    w.base (observed p profile c.initial c.a c.b c.pre) first second := by
  let e:=observed p profile c.initial c.a c.b c.pre
  let g:=w.graph e
  obtain ⟨wait,completed,waited⟩:=
    actual_classified_copy_completed p profile c w firstSlice firstB first firstEvent firstAccess firstHere firstClass
  obtain ⟨secondWait,secondCompleted,_⟩:=
    actual_classified_copy_completed p profile c w secondSlice secondB second secondEvent secondAccess secondHere secondClass
  have identities : g.AsyncIdentityRules:=
    observed_async_identities p profile c.initial c.a c.b c.pre w.rf w.co w.sc
  obtain ⟨issue,point,issued,owner,clock,issueEffect⟩:=
    completed_copy_actual_issue g identities second secondWait secondEvent
      ((geometry p).threadId c.thread) ((if secondB then 79 else 78)+15*secondSlice.val)
      secondHere secondClass.1 secondCompleted
  have waitPoint:=g.async_wait_program_point wait _ _ waited
  have waitBefore : g.po wait issue:=by
    refine ⟨_,_,waitPoint,issued,owner.symm,Or.inl ?_⟩
    rw [clock]
    cases secondB <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  exact Rel.tc_trans (copy_completion_in_unified_base g w.barriers w.mbarriers first wait completed)
    (Rel.tc_trans (g.po_into_wgmma_base w.barriers w.mbarriers waitBefore)
      (copy_issue_in_unified_base g w.barriers w.mbarriers issue second issueEffect))

#print axioms actual_classified_copy_completed
#print axioms same_thread_copy_writes_base
end AmpereTiledMatmul.Witness
