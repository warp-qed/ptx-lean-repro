import Common.Proof.Execution.Collectives.BulkDataRules
import Common.Proof.Execution.Collectives.BulkExecutionRules
import Common.PTX.MemoryModel.Protocols.AsyncGroups
import Common.Proof.Execution.Memory.FixedInputRules

namespace PTX.Model.MachineState

/-- One successful chunk inversion supplies the read/write event identities,
both validated accesses and their common payload. Byte equality is recovered
by relative indices, rather than inferred from a desired destination value. -/
theorem bulkCopyChunk_data_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunk firstQuery : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk firstQuery=.ok events) :
    ∃ payload read write,
      (∃ nextQuery,readMemoryBytes environment (geometry.threadId thread) oracle firstQuery spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) 16 (by decide)=.ok (payload,nextQuery)) ∧ payload.size=16 ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) payload 16=.ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.destination
        (destination+BitVec.ofNat 64 (16*chunk)) payload 16=.ok write ∧
      read.footprint.size=16 ∧ write.footprint.size=16 ∧
      (∀ i : Fin write.footprint.size,∃ j : Fin read.footprint.size,
        j.val=i.val ∧ write.payload i=read.payload j) ∧
      events=[
        ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*chunk),
          .memory ⟨.gpuThread (geometry.threadId thread),.load,
            spec.semantics.attributes,some read,none⟩⟩,
        ⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*chunk+1),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,
            spec.semantics.attributes,none,some write⟩⟩] := by
  obtain ⟨payload,read,write,nextQuery,hread,hr,hw,he⟩ :=
    bulkCopyChunk_event_provenance s geometry thread environment oracle spec source destination chunk firstQuery events h
  have hsize:=readMemoryBytes_size environment (geometry.threadId thread) oracle firstQuery spec.route.source
    (source+BitVec.ofNat 64 (16*chunk)) 16 (by decide) payload nextQuery hread
  obtain ⟨_,_,_,_,hrs,hrb,_⟩ := makeMemoryAccess_sound environment (geometry.threadId thread)
    spec.route.source (source+BitVec.ofNat 64 (16*chunk)) payload 16 read hr
  obtain ⟨_,_,_,_,hws,hwb,_⟩ := makeMemoryAccess_sound environment (geometry.threadId thread)
    spec.route.destination (destination+BitVec.ofNat 64 (16*chunk)) payload 16 write hw
  refine ⟨payload,read,write,⟨nextQuery,hread⟩,hsize,hr,hw,hrs.trans hsize,hws.trans hsize,?_,he⟩
  intro i
  let j : Fin read.footprint.size := ⟨i.val,by have hi := i.isLt; omega⟩
  refine ⟨j,rfl,?_⟩
  rw [MemoryAccess.payload_apply_of_heq write _ hws hwb i,
    MemoryAccess.payload_apply_of_heq read _ hrs hrb j]
  congr 1

/-- Every enumerated bulk-copy data event belongs to a checked chunk with
actual source/destination addresses, matching sixteen-byte payloads and the
same asynchronous identity. Enumeration adds no inter-chunk ordering. -/
theorem bulkCopyChunks_event_data_provenance
    (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) (source destination : BitVec 64)
    (chunks query : Nat) (events : List (Event SymbolicByte))
    (h : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,events))
    (event : Event SymbolicByte) (hevent : event ∈ events) :
    ∃ chunk firstQuery payload read write,
      chunk < chunks ∧ (∃ nextQuery,readMemoryBytes environment (geometry.threadId thread) oracle firstQuery spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) 16 (by decide)=.ok (payload,nextQuery)) ∧ payload.size=16 ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.source
        (source+BitVec.ofNat 64 (16*chunk)) payload 16=.ok read ∧
      makeMemoryAccess environment (geometry.threadId thread) spec.route.destination
        (destination+BitVec.ofNat 64 (16*chunk)) payload 16=.ok write ∧
      read.footprint.size=16 ∧ write.footprint.size=16 ∧
      (∀ i : Fin write.footprint.size,∃ j : Fin read.footprint.size,
        j.val=i.val ∧ write.payload i=read.payload j) ∧
      (event=⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*chunk),
          .memory ⟨.gpuThread (geometry.threadId thread),.load,
            spec.semantics.attributes,some read,none⟩⟩ ∨
       event=⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*chunk+1),
          .memory ⟨.gpuThread (geometry.threadId thread),.store,
            spec.semantics.attributes,none,some write⟩⟩) := by
  obtain ⟨chunk,firstQuery,piece,hlt,hchunk,he⟩ :=
    bulkCopyChunks_effect_provenance s geometry thread environment oracle spec source destination chunks query events h event hevent
  obtain ⟨payload,read,write,ho,hsize,hr,hw,hrs,hws,hbyte,hinventory⟩ :=
    bulkCopyChunk_data_provenance s geometry thread environment oracle spec source destination chunk firstQuery piece hchunk
  refine ⟨chunk,firstQuery,payload,read,write,hlt,ho,hsize,hr,hw,hrs,hws,hbyte,?_⟩
  simpa [hinventory] using he

#print axioms bulkCopyChunk_data_provenance
#print axioms bulkCopyChunks_event_data_provenance
end PTX.Model.MachineState


namespace PTX.Model.ExecutionGraph
open MachineState

/-- Outgoing completion always refers to data generated by the actual
bulk-copy evaluator, even when the surrounding graph has other operations. -/
theorem evalBulkCopy_outgoing_effects_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (before after : List (Event SymbolicByte)) (hroute : spec.route=.ctaToGlobal)
    (heval : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (hevents : g.events=before++next.events++after) :
    ∃ size source destination effects query,
      s.uint32Operand geometry thread spec.size=.ok size ∧
      s.bulkCopyChunks geometry thread environment oracle spec source destination (size/16)=.ok (query,effects) ∧
      effects.length=2*(size/16) ∧
      g.asyncIssue? (before.length+s.events.length)=some
        (⟨geometry.threadId thread,s.instruction,0,0⟩,
          ⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .bulkCopy⟩) ∧
      ∀ event ∈ effects,∀ id,g.event? id=some event →
        g.asyncEffectOf (before.length+s.events.length) id := by
  obtain ⟨size,source,destination,effects,query,hsize,hchunks,he,_⟩ :=
    evalBulkCopy_outgoing_event_provenance s next geometry thread environment oracle spec hroute heval
  have hcontext : g.events=(before++s.events)++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .bulkCopy⟩⟩]++effects++after := by
    simpa only [he,List.append_assoc] using hevents
  have hi : g.asyncIssue? (before.length+s.events.length)=some
      (⟨geometry.threadId thread,s.instruction,0,0⟩,
        ⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .bulkCopy⟩) := by
    simpa only [List.length_append] using
      (show g.asyncIssue? (before++s.events).length=_ by
        simp [asyncIssue?,event?,hcontext,List.append_assoc])
  refine ⟨size,source,destination,effects,query,hsize,hchunks,
    bulkCopyChunks_effect_count s geometry thread environment oracle spec source destination (size/16) query effects hchunks,hi,?_⟩
  intro event hmem id hevent
  obtain ⟨chunk,firstQuery,payload,read,write,_,_,_,_,_,_,_,_,hkind⟩ :=
    bulkCopyChunks_event_data_provenance s geometry thread environment oracle spec
      source destination (size/16) query effects hchunks event hmem
  rcases hkind with rfl | rfl
  all_goals exact ⟨_,_,_,hi,hevent,rfl⟩

#print axioms evalBulkCopy_outgoing_effects_in_context
end PTX.Model.ExecutionGraph


namespace PTX.Model.ExecutionGraph
open MachineState

/-- Actual outgoing data may complete at an actual required bulk-group wait.
Read-only completion additionally checks that this very effect has a read. -/
theorem evalBulkCopy_outgoing_group_completion_in_context
    (g : ExecutionGraph SymbolicByte) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (before after : List (Event SymbolicByte)) (hroute : spec.route=.ctaToGlobal)
    (heval : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (hevents : g.events=before++next.events++after)
    (waitId : Nat) (point : ProgramPoint) (pending : Nat) (kind : AsyncCompletionKind)
    (hwait : g.asyncWait? waitId=some (point,⟨.bulkCopy,pending,kind⟩))
    (hrequired : g.requiredGroup (before.length+s.events.length) waitId) :
    ∃ size source destination effects query,
      s.uint32Operand geometry thread spec.size=.ok size ∧
      s.bulkCopyChunks geometry thread environment oracle spec source destination (size/16)=.ok (query,effects) ∧
      ∀ event ∈ effects,∀ id operation,
        g.event? id=some event → g.memory? id=some operation →
        (kind=.full ∨ kind=.read ∧ operation.read.isSome) →
        g.groupCompletionOrder id waitId := by
  obtain ⟨size,source,destination,effects,query,hsize,hchunks,_,_,hdata⟩ :=
    evalBulkCopy_outgoing_effects_in_context g s next geometry thread environment oracle spec
      before after hroute heval hevents
  refine ⟨size,source,destination,effects,query,hsize,hchunks,?_⟩
  intro event hevent id operation hid hm hkind
  exact ⟨before.length+s.events.length,point,⟨.bulkCopy,pending,kind⟩,operation,
    hrequired,hdata event hevent id hid,hwait,hm,hkind⟩

#print axioms evalBulkCopy_outgoing_group_completion_in_context
end PTX.Model.ExecutionGraph
