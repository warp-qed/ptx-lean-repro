import Kernels.AmpereTiledMatmul.NativeWitnessCopyHistoryFrameProof
import Kernels.AmpereTiledMatmul.WitnessCopyCompletionProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Transfer the actual completed copy and its actual wait from the same
positive execution. The original dynamic group-count rule is retained. -/
theorem actual_classified_copy_completed (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (w : ConsistencyWitness) (slice : Fin (p.k.toNat/16)) (isB : Bool) (id : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph (observed p profile c.initial c.a c.b c.pre larger domain bytes)).event? id=some event)
    (classified : SharedCopyWriteAt p c.thread isB
      ((if isB then 79 else 78)+15*slice.val) event access) :
    ∃ wait,(w.graph (observed p profile c.initial c.a c.b c.pre larger domain bytes)).copyGroupCompletionOrder id wait ∧
      (w.graph (observed p profile c.initial c.a c.b c.pre larger domain bytes)).asyncWait? wait=some
        (⟨(geometry p).threadId c.thread,81+15*slice.val,0,0⟩,⟨.copy,0,.full⟩) := by
  have oldFound:=(native_event_lookup_iff p profile c.initial c.a c.b c.pre larger extension domain bytes w.rf w.co w.sc id event
    (by intro launch address;rw [classified.1];intro impossible;cases impossible)).mp found
  obtain ⟨wait,completed,waited⟩:=Witness.actual_classified_copy_completed p profile c w slice isB id event access oldFound classified
  refine ⟨wait,(copy_group_completion_iff p profile c.initial c.a c.b c.pre larger extension domain bytes w.rf w.co w.sc id wait).mpr completed,?_⟩
  change ((observed p profile c.initial c.a c.b c.pre larger domain bytes).toGraph w.rf w.co w.sc).asyncWait? wait=_
  rw [async_wait_lookup_eq p profile c.initial c.a c.b c.pre larger extension domain bytes w.rf w.co w.sc]
  exact waited

/-- A lane's real buffer writes in successive slices are ordered by its
actual wait and later issue. No new completion or dense matching axiom. -/
theorem same_thread_copy_writes_base (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (w : ConsistencyWitness)
    (firstSlice secondSlice : Fin (p.k.toNat/16)) (earlier : firstSlice.val<secondSlice.val)
    (firstB secondB : Bool) (first second : Nat)
    (firstEvent secondEvent : Event SymbolicByte) (firstAccess secondAccess : MemoryAccess SymbolicByte)
    (firstHere : (w.graph (observed p profile c.initial c.a c.b c.pre larger domain bytes)).event? first=some firstEvent)
    (secondHere : (w.graph (observed p profile c.initial c.a c.b c.pre larger domain bytes)).event? second=some secondEvent)
    (firstClass : SharedCopyWriteAt p c.thread firstB
      ((if firstB then 79 else 78)+15*firstSlice.val) firstEvent firstAccess)
    (secondClass : SharedCopyWriteAt p c.thread secondB
      ((if secondB then 79 else 78)+15*secondSlice.val) secondEvent secondAccess) :
    w.base (observed p profile c.initial c.a c.b c.pre larger domain bytes) first second := by
  let e:=observed p profile c.initial c.a c.b c.pre larger domain bytes
  let g:=w.graph e
  obtain ⟨wait,completed,waited⟩:=
    actual_classified_copy_completed p profile c larger extension domain bytes w firstSlice firstB first firstEvent firstAccess firstHere firstClass
  obtain ⟨secondWait,secondCompleted,_⟩:=
    actual_classified_copy_completed p profile c larger extension domain bytes w secondSlice secondB second secondEvent secondAccess secondHere secondClass
  have identities : g.AsyncIdentityRules:=
    actual_async_identities p profile c.initial c.a c.b c.pre larger extension domain bytes w.rf w.co w.sc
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
end AmpereTiledMatmul.NativeWitness
