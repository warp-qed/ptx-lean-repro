import Common.Proof.Execution.Memory.VectorMemoryWidthRules
import Common.Proof.Execution.Collectives.CollectiveMemoryEventInvariantRules

namespace PTX.Model

theorem ScalarType.memoryBytes_le_sixteen (type : ScalarType) (bytes : Nat)
    (width : type.memoryBytes=some bytes) : bytes≤16 := by
  cases type with
  | pred=>cases width
  | raw w | unsigned w | signed w=>
    cases w <;> simp_all [ScalarType.memoryBytes,IntegerWidth.bytes,IntegerWidth.bits] <;> omega
  | float f=>
    cases f <;> simp_all [ScalarType.memoryBytes,FloatFormat.bytes] <;> omega

theorem encoded_memory_value_le_sixteen (type : ScalarType) (value : Scalar)
    (encoded : EncodedScalar) (encoding : encodeMemoryValue type value=some encoded) :
    encoded.size≤16 :=
  type.memoryBytes_le_sixteen encoded.size (encodeMemoryValue_memoryBytes type value encoded encoding)

end PTX.Model

namespace PTX.Model.MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem evalAtomic_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic)
    (success : s.evalAtomic geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨data,valid⟩:=evalAtomic_data_provenance s next geometry thread environment oracle spec success
  rcases valid with ⟨pointer,answer,oldType,argument,argType,replacement,newValue,
    oldEncoding,newEncoding,readOK,writeOK,space,parameter,proxy,shape,state⟩
  have width : data.write.footprint.size=data.newBytes.size := by
    obtain ⟨_,_,_,_,size,_⟩:=makeMemoryAccess_sound environment (geometry.threadId thread)
      spec.space data.raw data.newBytes data.newBytes.size data.write writeOK
    exact size
  have small:=encoded_memory_value_le_sixteen spec.type data.newValue data.newBytes newEncoding
  have events : next.events=s.events++
      [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
        .memory (data.operation geometry thread spec)⟩] := by
    rw [state]
    cases destination : spec.dst <;> simp only [AtomicData.next,destination] <;> rfl
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  rw [events] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · simp only [List.mem_singleton] at emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    apply MemoryOperation.tensorMapWidthSeparated_of_generic _ proxy
    intro chosen writing
    have same:=Option.some.inj writing
    subst chosen
    omega

theorem bulkCopyChunk_memory_proxy
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunk firstQuery : Nat)
    (events : List (Event SymbolicByte)) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte)
    (success : s.bulkCopyChunk geometry thread environment oracle spec source destination chunk firstQuery=.ok events)
    (member : event∈events) (selected : event.memory?=some operation) :
    operation.attributes.proxy=.async := by
  obtain ⟨payload,read,write,_,_,_,_,_,_,_,eventsEq⟩:=
    bulkCopyChunk_data_provenance s geometry thread environment oracle spec source destination chunk firstQuery events success
  rw [eventsEq] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with first | last
  all_goals subst event
  all_goals have same:=Option.some.inj selected
  all_goals subst operation
  all_goals cases spec.semantics <;> rfl

theorem evalBulkCopy_fresh_memory_proxy
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (success : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (member : event∈next.events) (fresh : event∉s.events)
    (selected : event.memory?=some operation) :
    operation.attributes.proxy=.async := by
  have fromEffects (source destination : BitVec 64) (chunks query : Nat)
      (effects : List (Event SymbolicByte))
      (copy : s.bulkCopyChunks geometry thread environment oracle spec source destination chunks=.ok (query,effects))
      (inside : event∈effects) : operation.attributes.proxy=.async := by
    obtain ⟨chunk,firstQuery,piece,_,pieceOK,insidePiece⟩:=
      bulkCopyChunks_effect_provenance s geometry thread environment oracle spec source destination
        chunks query effects copy event inside
    exact bulkCopyChunk_memory_proxy s geometry thread environment oracle spec source destination
      chunk firstQuery piece event operation pieceOK insidePiece selected
  by_cases outgoing : spec.route=.ctaToGlobal
  · obtain ⟨size,source,destination,effects,query,_,copy,frame,_⟩:=
      evalBulkCopy_outgoing_event_provenance s next geometry thread environment oracle spec outgoing success
    rw [frame] at member
    simp only [List.append_assoc,List.mem_append,List.mem_singleton] at member
    rcases member with old | issue | effect
    · exact False.elim (fresh old)
    · subst event;cases selected
    · exact fromEffects source destination (size/16) query effects copy effect
  · obtain ⟨size,source,destination,effects,barrier,query,_,copy,frame,_⟩:=
      evalBulkCopy_incoming_event_provenance s next geometry thread environment oracle spec outgoing success
    rw [frame] at member
    simp only [List.append_assoc,List.mem_append,List.mem_singleton] at member
    rcases member with old | issue | effect | completion
    · exact False.elim (fresh old)
    · subst event;cases selected
    · exact fromEffects source destination (size/16) query effects copy effect
    · subst event;cases selected

theorem evalBulkCopy_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (success : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  have proxy:=evalBulkCopy_fresh_memory_proxy s next geometry thread environment oracle spec
    event operation success member fresh selected
  have facts:=evalBulkCopy_fresh_memory_shape_and_mapping s next geometry thread environment oracle
    spec event operation success member fresh selected
  apply MemoryOperation.tensorMapWidthSeparated_of_not_tensormap _
    (by rw [proxy];decide)
  intro chosen writing
  have width:=(facts.2 chosen (Or.inr writing)).1
  omega

theorem evalCpAsync_preserves_memory_widths
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : CpAsyncInstruction)
    (success : s.evalCpAsync geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsTensorMapWidthSeparated s.events) :
    MemoryEventsTensorMapWidthSeparated next.events := by
  obtain ⟨source,destination,count,read,write,query,_,_,_,_,evidence,frame,_⟩:=
    evalCpAsync_inputs_and_data_provenance s next geometry thread environment oracle spec success
  have writeSize : write.footprint.size=spec.size.bytes := by
    rcases evidence with ⟨_,_,_,made⟩ | ⟨_,payload,access,_,_,_,_,made⟩
    all_goals
      obtain ⟨_,_,_,_,size,_⟩:=makeMemoryAccess_sound environment (geometry.threadId thread)
        .sharedCTA destination _ spec.size.bytes write made
      exact size
  have small : write.footprint.size≤16 := by
    rw [writeSize]
    cases spec.size <;> decide
  apply memory_widths_of_fresh _ _ prior
  intro event operation member fresh selected
  rw [frame] at member
  rcases List.mem_append.mp member with old | effect
  · exact False.elim (fresh old)
  · cases sourceRead : read with
    | none=>
      simp only [sourceRead,cpAsyncEvents,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at effect
      rcases effect with control | writing
      · subst event;cases selected
      · subst event;cases selected
        apply MemoryOperation.tensorMapWidthSeparated_of_generic _ rfl
        intro chosen actual
        have same:=Option.some.inj actual
        subst chosen
        exact small
    | some access=>
      simp only [sourceRead,cpAsyncEvents,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at effect
      rcases effect with control | reading | writing
      · subst event;cases selected
      · subst event;cases selected
        apply MemoryOperation.tensorMapWidthSeparated_of_generic _ rfl
        intro chosen actual;cases actual
      · subst event;cases selected
        apply MemoryOperation.tensorMapWidthSeparated_of_generic _ rfl
        intro chosen actual
        have same:=Option.some.inj actual
        subst chosen
        exact small

#print axioms evalAtomic_preserves_memory_widths
#print axioms evalCpAsync_preserves_memory_widths
#print axioms evalBulkCopy_preserves_memory_widths
end PTX.Model.MachineState
