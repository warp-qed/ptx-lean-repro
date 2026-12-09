import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Execution.Memory.MemoryAccessRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual TMA write retains its element slot and real access width.
This is evaluator provenance, independent of payload values or completion. -/
theorem tma2DElements_write_slot
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (success : s.tma2DElements geometry thread environment oracle spec map x y destination
      firstDataQuery=.ok (query,events))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈events)
    (memory : event.memory?=some operation) (write : operation.write=some access) :
    ∃ element,element < map.elements ∧
      event.origin=.asynchronous (geometry.threadId thread) s.instruction 0 (2*element+2) ∧
      operation.attributes.proxy=.async ∧ access.footprint.size=map.element.bytes := by
  obtain ⟨element,q,reversed,n,piece,bound,step,here⟩:=
    tma2DElements_event_provenance s geometry thread environment oracle spec map x y destination
      query events success event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none=>
    obtain ⟨actual,made,next,pieces⟩:=tmaElementStep_oob_provenance s geometry thread environment oracle
      spec map x y destination q n element reversed (piece::reversed) source step
    rw [(List.cons.inj pieces).1] at here
    have equal:=List.mem_singleton.mp here
    subst event
    cases memory
    cases write
    obtain ⟨address,resolved,space,base,size,rest⟩:=makeMemoryAccess_sound
      environment (geometry.threadId thread) spec.destinationSpace _
        ⟨map.element.bytes,map.element.bytes_positive,fun _=>.bits 0⟩ map.element.bytes access made
    exact ⟨element,bound,rfl,rfl,size⟩
  | some sourceAddress=>
    obtain ⟨payload,readAccess,writeAccess,readPayload,readMade,writeMade,next,pieces⟩:=
      tmaElementStep_inbounds_provenance s geometry thread environment oracle spec map x y destination
        q n element sourceAddress reversed (piece::reversed) source step
    have width:=readMemoryBytes_size environment (geometry.threadId thread) oracle q .global
      (BitVec.ofNat 64 sourceAddress) map.element.bytes map.element.bytes_positive payload n readPayload
    rw [(List.cons.inj pieces).1] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with equal | equal
    · subst event
      cases memory
      cases write
    · subst event
      cases memory
      cases write
      obtain ⟨address,resolved,space,base,size,rest⟩:=makeMemoryAccess_sound environment
        (geometry.threadId thread) spec.destinationSpace _ payload payload.size access writeMade
      exact ⟨element,bound,rfl,rfl,size.trans width⟩

#print axioms tma2DElements_write_slot
end PTX.Model.MachineState
