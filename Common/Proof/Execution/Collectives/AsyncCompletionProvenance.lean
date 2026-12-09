
import Common.Proof.Execution.Collectives.TmaEventProvenance
import Common.Proof.Execution.Collectives.BulkExecutionRules
import Common.Proof.Execution.Collectives.BulkDataRules

namespace PTX.Model.ExecutionGraph

/-- Actual incoming-copy inventory identifies its own implicit completion.
The result is a provenance relation, not a data-to-control causality edge. -/
theorem incomingCopy_completeTxOf_in_context
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (barrier : ByteAddress) (bytes completeSlot : Nat)
    (before effects after : List (Event SymbolicByte))
    (hevents : g.events = before ++
      [⟨.program ⟨issuer,instruction,0,0⟩,
        .asyncIssue ⟨⟨issuer,instruction,0⟩,.mbarrier barrier bytes⟩⟩] ++ effects ++
      [⟨.asynchronous issuer instruction 0 completeSlot,
        .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx bytes) none⟩⟩] ++ after) :
    g.bulkCompleteTxOf before.length (before.length+1+effects.length) := by
  let p : ProgramPoint := ⟨issuer,instruction,0,0⟩
  let issue : AsyncIssueRecord := ⟨⟨issuer,instruction,0⟩,.mbarrier barrier bytes⟩
  let record : MBarrierRecord :=
    ⟨barrier,.release,.cluster,.update (.completeTx bytes) none⟩
  let complete : Event SymbolicByte :=
    ⟨.asynchronous issuer instruction 0 completeSlot,.mbarrier record⟩
  have hi : g.asyncIssue? before.length = some (p,issue) := by
    simp [asyncIssue?,event?,hevents,p,issue,List.append_assoc]
  have hc : g.event? (before.length+1+effects.length) = some complete := by
    simp only [event?,hevents,List.append_assoc,List.cons_append,List.nil_append]
    rw [List.getElem?_append_right (by omega)]
    have hindex : before.length+1+effects.length-before.length = effects.length+1 := by omega
    rw [hindex,List.getElem?_cons_succ]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [complete,record]
  refine ⟨p,issue,barrier,bytes,record,hi,rfl,
    ⟨p,issue,complete,hi,hc,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
  simp [mbarrier?,hc,complete]

theorem evalBulkCopy_incoming_completeTxOf_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (before after : List (Event SymbolicByte)) (hroute : spec.route ≠ .ctaToGlobal)
    (heval : s.evalBulkCopy geometry thread environment oracle spec = .ok next)
    (hevents : g.events = before ++ next.events ++ after) :
    ∃ size, s.uint32Operand geometry thread spec.size = .ok size ∧
      g.bulkCompleteTxOf (before.length+s.events.length)
        (before.length+s.events.length+1+2*(size/16)) := by
  obtain ⟨size,source,destination,effects,barrier,query,hs,hchunks,he,_⟩ :=
    MachineState.evalBulkCopy_incoming_event_provenance s next geometry thread
      environment oracle spec hroute heval
  have hlen := MachineState.bulkCopyChunks_effect_count s geometry thread
    environment oracle spec source destination (size/16) query effects hchunks
  have hcontext : g.events = (before++s.events) ++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.mbarrier barrier size⟩⟩] ++ effects ++
      [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*(size/16)),
        .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx size) none⟩⟩] ++ after := by
    simpa only [he,List.append_assoc] using hevents
  refine ⟨size,hs,?_⟩
  simpa only [List.length_append,hlen] using
    incomingCopy_completeTxOf_in_context g (geometry.threadId thread) s.instruction
      barrier size (2*(size/16)) (before++s.events) effects after hcontext

theorem evalTma2D_completeTxOf_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (before after : List (Event SymbolicByte))
    (heval : s.evalTma2D geometry thread environment oracle spec = .ok next)
    (hevents : g.events = before ++ next.events ++ after) :
    ∃ (map : TensorMap2D) (effects : List (Event SymbolicByte)),
      (∃ descriptorAddress firstDataQuery,
        s.memoryPointer geometry thread spec.tensorMap=.ok descriptorAddress ∧
        MachineState.readTensorMapInput environment (geometry.threadId thread) oracle s.query .generic descriptorAddress=
          .ok (map,firstDataQuery)) ∧
      g.bulkCompleteTxOf (before.length+s.events.length)
        (before.length+s.events.length+3+effects.length) := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,hm,_,_,he,_⟩ :=
    MachineState.evalTma2D_event_provenance s next geometry thread environment oracle spec heval
  let descriptorIssue : Event SymbolicByte :=
    ⟨.program ⟨geometry.threadId thread,s.instruction,1,0⟩,
      .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,1⟩,.group .bulkCopy⟩⟩
  have hcontext : g.events = (before++s.events) ++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,
          .mbarrier barrier map.transferBytes⟩⟩] ++
      (descriptorIssue::descriptor::effects) ++
      [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*map.elements+1),
        .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩] ++
      after := by
    simpa only [he,tma2DEvents,descriptorIssue,List.append_assoc,List.cons_append,
      List.nil_append] using hevents
  obtain ⟨descriptorAddress,pointer,input⟩:=hm
  refine ⟨map,effects,⟨descriptorAddress,firstDataQuery,pointer,input⟩,?_⟩
  have hc := incomingCopy_completeTxOf_in_context g (geometry.threadId thread) s.instruction
    barrier map.transferBytes (2*map.elements+1) (before++s.events)
      (descriptorIssue::descriptor::effects) after hcontext
  have hindex : (before++s.events).length+1+
      (descriptorIssue::descriptor::effects).length =
      before.length+s.events.length+3+effects.length := by
    simp only [List.length_append,List.length_cons]
    omega
  rw [hindex] at hc
  simpa only [List.length_append] using hc

end PTX.Model.ExecutionGraph
