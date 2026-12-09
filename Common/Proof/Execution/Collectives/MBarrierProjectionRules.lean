import Common.Proof.Execution.Collectives.TmaBarrierEventRules
import Common.Proof.Execution.Collectives.WgmmaBarrierEventRules
namespace PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof projection retaining actual origin and full mbarrier record.
The resulting list is not an atomic-object serialization or a memory order. -/
def Event.mbarrierOnly? (event : Event SymbolicByte) : Option (Event SymbolicByte):=
  match event.kind with | .mbarrier _=>some event | _=>none

def mbarrierEvents (events : List (Event SymbolicByte)) : List (Event SymbolicByte):=
  events.filterMap Event.mbarrierOnly?

theorem mbarrierEvents_append (first last : List (Event SymbolicByte)) :
    mbarrierEvents (first++last)=mbarrierEvents first++mbarrierEvents last:=List.filterMap_append

theorem mbarrierEvents_empty_of_memory (events : List (Event SymbolicByte))
    (memory : ∀ event∈events,∃ operation,event.kind=.memory operation) : mbarrierEvents events=[]:=by
  apply List.filterMap_eq_nil_iff.mpr
  intro event member
  obtain ⟨operation,kind⟩:=memory event member
  simp [Event.mbarrierOnly?,kind]

namespace MachineState
/-- Actual successful TMA adds exactly one barrier record. Its map and
address are recovered from its evaluator, with no expected map premise. -/
theorem evalTma2D_mbarrier_projection (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (memory : MemoryEnvironment) (O : Oracle) (spec : Tma2DInstruction)
    (success : s.evalTma2D geometry thread memory O spec=.ok next) :
    ∃ (map : TensorMap2D) (barrier : ByteAddress),
      (∃ address firstDataQuery,
        s.memoryPointer geometry thread spec.tensorMap=.ok address ∧
        readTensorMapInput memory (geometry.threadId thread) O s.query .generic address=
          .ok (map,firstDataQuery)) ∧
      s.mbarrierAddress geometry thread memory
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrier ∧
      mbarrierEvents next.events=mbarrierEvents s.events++
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*map.elements+1),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩]:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    evalTma2D_inputs_and_data_provenance s next geometry thread memory O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=tensorMapRead_event_provenance s geometry thread memory
    spec map descriptor descriptorRead
  have empty:=mbarrierEvents_empty_of_memory effects
    (tma2DElements_effect_memory s geometry thread memory O spec map x.toInt y.toInt destination query effects data)
  refine ⟨map,barrier,by obtain ⟨address,pointer,input⟩:=mapRead;exact ⟨address,firstDataQuery,pointer,input⟩,barrierRead,?_⟩
  rw [events]
  simp only [tma2DEvents,mbarrierEvents_append,empty,List.append_nil]
  simp [mbarrierEvents,Event.mbarrierOnly?,descriptorEq]

theorem WgmmaData.mbarrier_projection {spec : WgmmaInstruction} (data : WgmmaData spec)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (O : Oracle)
    (valid : data.Valid s next geometry thread memory O) :
    mbarrierEvents next.events=mbarrierEvents s.events:=by
  have aEmpty:=mbarrierEvents_empty_of_memory data.a.events
    (readWgmmaA_memory_events s geometry thread memory O spec data.a valid.aInputs)
  have bEmpty : mbarrierEvents (data.bEvents s geometry thread)=[]:=by
    apply mbarrierEvents_empty_of_memory
    intro event member
    obtain ⟨i,here,rfl⟩:=List.mem_map.mp member
    exact ⟨_,rfl⟩
  rw [valid.nextState,data.emitted_events]
  simp only [mbarrierEvents_append,aEmpty,bEmpty,List.append_nil]
  simp [mbarrierEvents,Event.mbarrierOnly?,WgmmaData.operation,WgmmaData.issue]
end MachineState
#print axioms mbarrierEvents_append
#print axioms mbarrierEvents_empty_of_memory
#print axioms MachineState.evalTma2D_mbarrier_projection
#print axioms MachineState.WgmmaData.mbarrier_projection
end PTX.Model
