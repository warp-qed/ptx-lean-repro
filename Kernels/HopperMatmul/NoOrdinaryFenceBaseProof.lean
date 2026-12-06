import Kernels.HopperMatmul.RawExecutionProof
import Common.PTX.TmaBarrierEventRules
import Common.PTX.WgmmaBarrierEventRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Absence of ordinary memory fences in this actual source, on EVERY origin.
Proxy fences and WGMMA fence controls are retained and do not match .fence.
This is proved provenance, not an extra Pre or consistency condition. -/
def OrdinaryFenceFreeEvent (event : Event SymbolicByte) : Prop:=
  ∀ (origin : EventOrigin) (semantics : FenceSemantics) (scope : Scope),
    event=⟨origin,.fence semantics scope⟩ → False

def OrdinaryFenceFreeState (state : MachineState) : Prop:=
  ∀ event∈state.events,OrdinaryFenceFreeEvent event

def isOrdinaryFenceKind : EventKind SymbolicByte → Bool
  | .fence ..=>true | _=>false

theorem ordinary_fence_free_nonissue (event : Event SymbolicByte)
    (other : isOrdinaryFenceKind event.kind=false) : OrdinaryFenceFreeEvent event:=by
  intro origin semantics scope equal
  rw [equal] at other
  cases other

theorem ordinary_fence_free_of_events_equal (first last : MachineState)
    (equal : last.events=first.events) (property : OrdinaryFenceFreeState first) : OrdinaryFenceFreeState last:=by
  simpa only [OrdinaryFenceFreeState,equal] using property

theorem ordinary_fence_free_emit_kinds (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (kinds : List (EventKind SymbolicByte))
    (property : OrdinaryFenceFreeState state) (other : ∀ kind∈kinds,isOrdinaryFenceKind kind=false) :
    OrdinaryFenceFreeState (state.emitKinds (geometry p) thread kinds):=by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩:=List.mem_map.mp fresh
    apply ordinary_fence_free_nonissue
    exact other kind (List.fst_mem_of_mem_zipIdx inKinds)

theorem ordinary_fence_free_after_tma (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState) (property : OrdinaryFenceFreeState state)
    (success : state.evalTma2D (geometry p) thread (memory p) O spec=.ok next) : OrdinaryFenceFreeState next:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p) O spec success
  intro event member origin semantics scope equal
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old origin semantics scope equal
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorHere) | effect) | completion
    · rw [issue] at equal;cases equal
    · rw [descriptorIssue] at equal;cases equal
    · rw [descriptorHere] at equal
      obtain ⟨raw,access,pointer,read,descriptorEq⟩:=MachineState.tensorMapRead_event_provenance state
        (geometry p) thread (memory p) spec map descriptor descriptorRead
      rw [descriptorEq] at equal
      cases equal
    · obtain ⟨operation,form⟩:=MachineState.tma2DElements_effect_memory state (geometry p) thread (memory p) O
        spec map x.toInt y.toInt destination query effects data event effect
      have kindEq:=congrArg Event.kind equal
      rw [form] at kindEq
      cases kindEq
    · rw [completion] at equal;cases equal

theorem ordinary_fence_free_after_multiply (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : OrdinaryFenceFreeState state)
    (valid : data.Valid state next (geometry p) thread (memory p) O) : OrdinaryFenceFreeState next:=by
  intro event member origin semantics scope equal
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | operation | issue) | aRead) | bRead
  · exact property event old origin semantics scope equal
  · rw [operation] at equal;cases equal
  · rw [issue] at equal;cases equal
  · obtain ⟨operation,form⟩:=MachineState.readWgmmaA_memory_events state (geometry p) thread (memory p) O
      multiplySpec data.a valid.aInputs event aRead
    have kindEq:=congrArg Event.kind equal
    rw [form] at kindEq
    cases kindEq
  · obtain ⟨i,here,rfl⟩:=List.mem_map.mp bRead
    cases equal

#print axioms ordinary_fence_free_nonissue
#print axioms ordinary_fence_free_of_events_equal
#print axioms ordinary_fence_free_emit_kinds
#print axioms ordinary_fence_free_after_tma
#print axioms ordinary_fence_free_after_multiply
end HopperMatmul
