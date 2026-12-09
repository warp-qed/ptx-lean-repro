import Common.Proof.Execution.Collectives.CpAsyncDataRules
import Common.PTX.Semantics.CopyMBarrier
import Common.PTX.MemoryModel.Protocols.CopyMBarrierProtocol
import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Model.MachineState

/-- Control-event inventory of one ordinary-copy tracking instruction.
It reserves one pending arrival unless .noinc is present. The asynchronous
arrival is separate from the issuer's program order. -/
def copyMBarrierControlEvents (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (noIncrement : Bool) : List (Event SymbolicByte) :=
  [⟨.program ⟨issuer,instruction,0,0⟩,
    .asyncIssue ⟨⟨issuer,instruction,0⟩,.copyMBarrier address (!noIncrement)⟩⟩] ++
  (if !noIncrement then
    [⟨.program ⟨issuer,instruction,1,1⟩,
      .mbarrier ⟨address,.relaxed,.cta,.update (.expectArrival 1) none⟩⟩] else []) ++
  [⟨.asynchronous issuer instruction 0 0,
    .mbarrier ⟨address,.relaxed,.cta,.update (.arrive 1 false 0 false) none⟩⟩]

theorem evalCopyMBarrier_event_provenance
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : CopyMBarrierInstruction)
    (h : s.evalCopyMBarrier geometry thread environment spec=.ok next) :
    ∃ address,
      s.mbarrierAddress geometry thread environment
        ⟨spec.space,spec.address,.relaxed,.cta,.invalidate⟩=.ok address ∧
      next.events=s.events++copyMBarrierControlEvents (geometry.threadId thread) s.instruction address spec.noIncrement ∧
      next.pc=s.pc+1 ∧ next.instruction=s.instruction+1 ∧
      next.query=s.query ∧ next.registers=s.registers ∧ next.status=s.status := by
  unfold evalCopyMBarrier at h
  split at h
  · cases h
  · cases ha : s.mbarrierAddress geometry thread environment
        ⟨spec.space,spec.address,.relaxed,.cta,.invalidate⟩ with
    | error fault => simp [ha,bind,Except.bind] at h
    | ok address =>
      simp only [ha,bind,Except.bind,pure,Except.pure] at h
      cases h
      refine ⟨address,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
      simp [copyMBarrierControlEvents,List.append_assoc,MachineState.advance]

theorem copyMBarrierControlEvents_length (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (noIncrement : Bool) :
    (copyMBarrierControlEvents issuer instruction address noIncrement).length=
      if noIncrement then 2 else 3 := by
  cases noIncrement <;> rfl

#print axioms evalCopyMBarrier_event_provenance
end PTX.Model.MachineState

namespace PTX.Model.ExecutionGraph
open MachineState

theorem copyMBarrierControlEvents_issue_in_context
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (noIncrement : Bool)
    (before after : List (Event SymbolicByte))
    (he : g.events=before++copyMBarrierControlEvents issuer instruction address noIncrement++after) :
    g.asyncIssue? before.length=some
      (⟨issuer,instruction,0,0⟩,⟨⟨issuer,instruction,0⟩,.copyMBarrier address (!noIncrement)⟩) := by
  cases noIncrement <;> simp [asyncIssue?,event?,he,copyMBarrierControlEvents,List.append_assoc]

theorem copyMBarrierControlEvents_arrival_in_context
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (noIncrement : Bool)
    (before after : List (Event SymbolicByte))
    (he : g.events=before++copyMBarrierControlEvents issuer instruction address noIncrement++after) :
    g.copyMBarrierArrivalOf before.length (before.length+(if noIncrement then 1 else 2)) := by
  have hi := copyMBarrierControlEvents_issue_in_context g issuer instruction address noIncrement before after he
  have ha : g.event? (before.length+(if noIncrement then 1 else 2))=some
      ⟨.asynchronous issuer instruction 0 0,
        .mbarrier ⟨address,.relaxed,.cta,.update (.arrive 1 false 0 false) none⟩⟩ := by
    cases noIncrement <;> simp [event?,he,copyMBarrierControlEvents,List.append_assoc]
  refine ⟨_,_,address,!noIncrement,
    ⟨address,.relaxed,.cta,.update (.arrive 1 false 0 false) none⟩,
    hi,rfl,⟨_,_,_,hi,ha,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [mbarrier?,ha]

theorem copyMBarrierControlEvents_reserve_in_context
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (before after : List (Event SymbolicByte))
    (he : g.events=before++copyMBarrierControlEvents issuer instruction address false++after) :
    g.copyMBarrierReserveOf before.length (before.length+1) := by
  have hi := copyMBarrierControlEvents_issue_in_context g issuer instruction address false before after he
  have hr : g.event? (before.length+1)=some
      ⟨.program ⟨issuer,instruction,1,1⟩,
        .mbarrier ⟨address,.relaxed,.cta,.update (.expectArrival 1) none⟩⟩ := by
    simp [event?,he,copyMBarrierControlEvents,List.append_assoc]
  exact ⟨_,_,address,_,_,_,hi,rfl,hr,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem evalCopyMBarrier_arrival_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : CopyMBarrierInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalCopyMBarrier geometry thread environment spec=.ok next)
    (hevents : g.events=before++next.events++after) :
    ∃ address,
      s.mbarrierAddress geometry thread environment
        ⟨spec.space,spec.address,.relaxed,.cta,.invalidate⟩=.ok address ∧
      g.asyncIssue? (before.length+s.events.length)=some
        (⟨geometry.threadId thread,s.instruction,0,0⟩,
          ⟨⟨geometry.threadId thread,s.instruction,0⟩,.copyMBarrier address (!spec.noIncrement)⟩) ∧
      g.copyMBarrierArrivalOf (before.length+s.events.length)
        (before.length+s.events.length+(if spec.noIncrement then 1 else 2)) := by
  obtain ⟨address,ha,he,_⟩ := evalCopyMBarrier_event_provenance s next geometry thread environment spec heval
  have hc : g.events=(before++s.events)++
      copyMBarrierControlEvents (geometry.threadId thread) s.instruction address spec.noIncrement++after := by
    simpa only [he,List.append_assoc] using hevents
  refine ⟨address,ha,?_,?_⟩
  · simpa only [List.length_append] using copyMBarrierControlEvents_issue_in_context g
      (geometry.threadId thread) s.instruction address spec.noIncrement (before++s.events) after hc
  · simpa only [List.length_append] using copyMBarrierControlEvents_arrival_in_context g
      (geometry.threadId thread) s.instruction address spec.noIncrement (before++s.events) after hc

#print axioms copyMBarrierControlEvents_arrival_in_context
#print axioms evalCopyMBarrier_arrival_in_context

theorem copyMBarrierControlEvents_arrival_outside_po
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (noIncrement : Bool)
    (before after : List (Event SymbolicByte))
    (he : g.events=before++copyMBarrierControlEvents issuer instruction address noIncrement++after) :
    (∀ other,¬g.po (before.length+(if noIncrement then 1 else 2)) other) ∧
      (∀ other,¬g.po other (before.length+(if noIncrement then 1 else 2))) := by
  have ha : g.event? (before.length+(if noIncrement then 1 else 2))=some
      ⟨.asynchronous issuer instruction 0 0,
        .mbarrier ⟨address,.relaxed,.cta,.update (.arrive 1 false 0 false) none⟩⟩ := by
    cases noIncrement <;> simp [event?,he,copyMBarrierControlEvents,List.append_assoc]
  exact g.async_not_in_po _ _ issuer instruction 0 0 ha rfl

theorem copyMBarrierControlEvents_noinc_no_reserve
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (address : ByteAddress) (before after : List (Event SymbolicByte))
    (he : g.events=before++copyMBarrierControlEvents issuer instruction address true++after)
    (id : Nat) :
    ¬g.copyMBarrierReserveOf before.length id := by
  rintro ⟨point,record,a,event,reservePoint,control,hi,hcompletion,_⟩
  rw [copyMBarrierControlEvents_issue_in_context g issuer instruction address true before after he] at hi
  cases hi
  cases hcompletion

theorem evalCopyMBarrier_reserve_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : CopyMBarrierInstruction)
    (before after : List (Event SymbolicByte))
    (hinc : spec.noIncrement=false)
    (heval : s.evalCopyMBarrier geometry thread environment spec=.ok next)
    (hevents : g.events=before++next.events++after) :
    g.copyMBarrierReserveOf (before.length+s.events.length)
      (before.length+s.events.length+1) := by
  obtain ⟨address,_,he,_⟩ := evalCopyMBarrier_event_provenance s next geometry thread environment spec heval
  have hc : g.events=(before++s.events)++
      copyMBarrierControlEvents (geometry.threadId thread) s.instruction address false++after := by
    simpa only [he,hinc,List.append_assoc] using hevents
  simpa only [List.length_append] using copyMBarrierControlEvents_reserve_in_context g
    (geometry.threadId thread) s.instruction address (before++s.events) after hc

/-- Actual copy data, followed by a real tracking arrival and an acquiring wait
that observes that same arrival. Visibility is inserted only in the existing
nontransitive byte relation, never as a data-to-control base-causality edge. -/
theorem evalCpAsync_mbarrier_wait_cause_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (hevents : g.events=before++next.events++after)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (arrivalIssue arrival waitId readId : Nat) (waitRecord : MBarrierRecord)
    (harrival : g.copyMBarrierArrivalOf arrivalIssue arrival)
    (hrequest : g.po (before.length+s.events.length) arrivalIssue)
    (hobserves : g.observesCopyMBarrier matching arrival waitId)
    (hwait : g.mbarrier? waitId=some waitRecord) (hacquire : waitRecord.hasAcquire=true)
    (hafter : g.po waitId readId) (hproxy : g.memoryProxy readId .generic) :
    ∃ source destination count read write query,
      s.CpAsyncDataEvidence geometry thread environment oracle spec source destination count read write query ∧
      (∀ (i : Fin write.footprint.size) (byte : PhysicalByte),
        g.layoutAt (before.length+s.events.length+1+read.toList.length) (write.footprint.byteAt i)=some byte →
        g.accessesAddress readId (write.footprint.byteAt i) byte →
        g.wgmmaAwareCause barriers matching byte
          (before.length+s.events.length+1+read.toList.length) readId) := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,hdata,he,_,_⟩ :=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec heval
  have hc : g.events=(before++s.events)++
      cpAsyncEvents (geometry.threadId thread) s.instruction read write++after := by
    simpa only [he,List.append_assoc] using hevents
  have hi := cpAsyncEvents_issue_in_context g (geometry.threadId thread) s.instruction read write
    (before++s.events) after hc
  have hw := cpAsyncEvents_write_in_context g (geometry.threadId thread) s.instruction read write
    (before++s.events) after hc
  simp only [List.length_append] at hi hw
  have htracks : g.copyMBarrierTracks (before.length+s.events.length) arrivalIssue arrival :=
    ⟨_,_,hi,rfl,hrequest,harrival⟩
  have hcompletion : g.copyMBarrierAcquiringCompletion matching
      (before.length+s.events.length+1+read.toList.length) waitId :=
    ⟨_,arrivalIssue,arrival,waitRecord,hw.1,(by simp [hw.2]),htracks,hobserves,hwait,hacquire⟩
  refine ⟨source,destination,count,read,write,query,hdata,?_⟩
  intro i byte hlayout hread
  have hwrite : g.accessesAddress
      (before.length+s.events.length+1+read.toList.length) (write.footprint.byteAt i) byte :=
    ⟨hlayout,_,write,hw.2,Or.inr rfl,write.footprint.at_mem i⟩
  have hpw : g.memoryProxy (before.length+s.events.length+1+read.toList.length) .generic :=
    ⟨_,hw.2,rfl⟩
  have hpublication : g.copyMBarrierCause matching
      (g.copyAwareBaseCausality barriers matching) byte
      (before.length+s.events.length+1+read.toList.length) readId :=
    ⟨waitId,_,_,hcompletion,hwrite,hread,hpw,hproxy,
      Or.inl ⟨rfl,g.po_into_copy_aware_base barriers matching hafter⟩⟩
  exact g.copy_aware_cause_subset_wgmma_cause barriers matching byte
    (g.copy_mbarrier_publication_into_copy_aware_cause barriers matching byte _ _ hpublication)

/-- A relaxed observation may validate completion but cannot publish copy data
through the instruction-specific acquiring-completion relation. -/
theorem relaxed_wait_no_copy_mbarrier_publication
    (g : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (effect waitId : Nat) (record : MBarrierRecord)
    (hrecord : g.mbarrier? waitId=some record) (hrelaxed : record.semantics=.relaxed) :
    ¬g.copyMBarrierAcquiringCompletion matching effect waitId := by
  intro h
  obtain ⟨other,ho,ha⟩ := g.copy_mbarrier_needs_acquiring_wait matching effect waitId h
  rw [hrecord] at ho
  cases ho
  cases hop : record.operation <;> simp [MBarrierRecord.hasAcquire,hop,hrelaxed] at ha

#print axioms evalCpAsync_mbarrier_wait_cause_in_context
#print axioms relaxed_wait_no_copy_mbarrier_publication

end PTX.Model.ExecutionGraph
