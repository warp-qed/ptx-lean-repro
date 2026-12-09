import Common.Proof.Execution.Collectives.BulkByteTransport
import Common.Proof.Execution.Collectives.BulkExecutionRules
import Common.Proof.Correspondence.ConflictSpecification

namespace PTX.Model.MachineState

/-- Actual represented bulk data events have legal operation shape and
mapped, naturally aligned16-byte facets. For relaxed.b128 this is the
explicit ISA element width, not a64-bit scalar decomposition. For weak
forms this theorem describes the implemented grouping only; it does not
certify its full ISA race/atomicity correspondence. -/
theorem bulkCopyChunk_memory_shape_and_mapping
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunk firstQuery : Nat)
    (events : List (Event SymbolicByte)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte)
    (success : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk firstQuery=.ok events)
    (member : event∈events) (selected : event.memory?=some operation) :
    operation.wellFormed ∧
      ∀ access,(operation.read=some access ∨ operation.write=some access) →
        access.footprint.size=16 ∧ access.footprint.base.toNat%16=0 ∧
          access.footprint.allocated environment.layout := by
  obtain ⟨payload,read,write,_,_,readOK,writeOK,readSize,writeSize,_,eventsEq⟩ :=
    bulkCopyChunk_data_provenance s geometry thread environment oracle spec
      source destination chunk firstQuery events success
  have aligned (space : AddressSpace) (raw : BitVec 64) (access : MemoryAccess SymbolicByte)
      (made : makeMemoryAccess environment (geometry.threadId thread) space raw payload 16=.ok access) :
      access.footprint.base.toNat%16=0 := by
    obtain ⟨resolved,_,_,base,_,_,_,_,offsetAligned,_,_⟩ :=
      makeMemoryAccess_sound environment (geometry.threadId thread) space raw payload 16 access made
    rw [base]
    exact offsetAligned
  have readFacts : read.footprint.size=16 ∧ read.footprint.base.toNat%16=0 ∧
      read.footprint.allocated environment.layout :=
    ⟨readSize,aligned _ _ read readOK,
      makeMemoryAccess_allocated environment (geometry.threadId thread) _ _ payload 16 read readOK⟩
  have writeFacts : write.footprint.size=16 ∧ write.footprint.base.toNat%16=0 ∧
      write.footprint.allocated environment.layout :=
    ⟨writeSize,aligned _ _ write writeOK,
      makeMemoryAccess_allocated environment (geometry.threadId thread) _ _ payload 16 write writeOK⟩
  rw [eventsEq] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with first | last
  · subst event
    have same:=Option.some.inj selected
    subst operation
    constructor
    · cases sem : spec.semantics <;>
        simp [BulkCopySemantics.attributes,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
    · intro access facet
      rcases facet with reading | writing
      · have same:=Option.some.inj reading
        subst access
        exact readFacts
      · cases writing
  · subst event
    have same:=Option.some.inj selected
    subst operation
    constructor
    · cases sem : spec.semantics <;>
        simp [BulkCopySemantics.attributes,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
    · intro access facet
      rcases facet with reading | writing
      · cases reading
      · have same:=Option.some.inj writing
        subst access
        exact writeFacts

/-- Every freshly emitted memory event of an actual successful bulk opcode,
including incoming/outgoing routes, obtains the conflict representation's
shape/mapping obligations from the real address guards. Issue and completion
control records are not silently treated as memory accesses. -/
theorem evalBulkCopy_fresh_memory_shape_and_mapping
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (success : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (member : event∈next.events) (fresh : event∉s.events)
    (selected : event.memory?=some operation) :
    operation.wellFormed ∧
      ∀ access,(operation.read=some access ∨ operation.write=some access) →
        access.footprint.size=16 ∧ access.footprint.base.toNat%16=0 ∧
          access.footprint.allocated environment.layout := by
  have fromEffects (source destination : BitVec 64) (chunks query : Nat)
      (effects : List (Event SymbolicByte))
      (copy : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,effects))
      (inside : event∈effects) :
      operation.wellFormed ∧
        ∀ access,(operation.read=some access ∨ operation.write=some access) →
          access.footprint.size=16 ∧ access.footprint.base.toNat%16=0 ∧
            access.footprint.allocated environment.layout := by
    obtain ⟨chunk,firstQuery,piece,_,pieceOK,insidePiece⟩ :=
      bulkCopyChunks_effect_provenance s geometry thread environment oracle spec
        source destination chunks query effects copy event inside
    exact bulkCopyChunk_memory_shape_and_mapping s geometry thread environment oracle spec
      source destination chunk firstQuery piece event operation pieceOK insidePiece selected
  by_cases outgoing : spec.route=.ctaToGlobal
  · obtain ⟨size,source,destination,effects,query,_,copy,frame,_⟩ :=
      evalBulkCopy_outgoing_event_provenance s next geometry thread environment oracle spec outgoing success
    rw [frame] at member
    simp only [List.append_assoc,List.mem_append,List.mem_singleton] at member
    rcases member with prior | issue | effect
    · exact False.elim (fresh prior)
    · subst event
      cases selected
    · exact fromEffects source destination (size/16) query effects copy effect
  · obtain ⟨size,source,destination,effects,barrier,query,_,copy,frame,_⟩ :=
      evalBulkCopy_incoming_event_provenance s next geometry thread environment oracle spec outgoing success
    rw [frame] at member
    simp only [List.append_assoc,List.mem_append,List.mem_singleton] at member
    rcases member with prior | issue | effect | completion
    · exact False.elim (fresh prior)
    · subst event
      cases selected
    · exact fromEffects source destination (size/16) query effects copy effect
    · subst event
      cases selected

#print axioms bulkCopyChunk_memory_shape_and_mapping
#print axioms evalBulkCopy_fresh_memory_shape_and_mapping
end PTX.Model.MachineState
