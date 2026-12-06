import Common.PTX.WgmmaBarrierEventRules
import Kernels.HopperMatmul.RawExecutionProof
import Common.PTX.AsyncOperandOwnershipRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Source-only absence of constructs that this actual Hopper body does not
use. This is NOT a public model instruction-admission predicate. -/
def SourceUnusedProtocolKindsAbsent : EventKind SymbolicByte → Prop
  | .placementRead _ | .shuffle _ | .mma16816 _ | .ldMatrix _=>False
  | .asyncIssue record=>match record.completion with | .copyMBarrier ..=>False | _=>True
  | _=>True

/-- Only auxiliary metadata needed for the remaining ORIGINAL acceptance
fields: actual memory issuer, actual absent kinds, and actual proxy forms.
No memory-value, result, ordering or consistency assumption is included. -/
def SourceEventFrame (event : Event SymbolicByte) : Prop:=
  event.ownershipOK ∧ SourceUnusedProtocolKindsAbsent event.kind ∧
    ∀ point fence,event.origin=.program point → event.kind=.proxyFence fence → fence.supportedFor point.thread

def SourceEventFrameState (state : MachineState) : Prop:=∀ event∈state.events,SourceEventFrame event

theorem source_event_frame_memory (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (kind : event.kind=.memory operation) (ownership : event.ownershipOK) : SourceEventFrame event:=by
  refine ⟨ownership,?_,?_⟩
  · rw [kind];trivial
  · intro point fence origin proxy
    have bad:=kind.symm.trans proxy
    cases bad

theorem source_event_frame_initial (p : Params) (thread : ThreadCoord (geometry p)) :
    SourceEventFrameState (MachineState.initial (geometry p) thread):=by
  intro event member
  change event∈[_] at member
  rw [List.mem_singleton.mp member]
  simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?]

theorem source_event_frame_of_events_equal (first last : MachineState) (equal : last.events=first.events)
    (property : SourceEventFrameState first) : SourceEventFrameState last:=by
  simpa only [SourceEventFrameState,equal] using property

theorem source_event_frame_append (first last : MachineState) (fresh : List (Event SymbolicByte))
    (equal : last.events=first.events++fresh) (property : SourceEventFrameState first)
    (newFacts : ∀ event∈fresh,SourceEventFrame event) : SourceEventFrameState last:=by
  intro event member
  rw [equal] at member
  rcases List.mem_append.mp member with old | added
  · exact property event old
  · exact newFacts event added

theorem source_event_frame_emit_kinds (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (kinds : List (EventKind SymbolicByte)) (property : SourceEventFrameState state)
    (fresh : ∀ kind∈kinds,∀ point : ProgramPoint,point.thread=(geometry p).threadId thread →
      SourceEventFrame ⟨.program point,kind⟩) :
    SourceEventFrameState (state.emitKinds (geometry p) thread kinds):=by
  intro event member
  rcases List.mem_append.mp member with old | added
  · exact property event old
  · obtain ⟨⟨kind,slot⟩,inList,rfl⟩:=List.mem_map.mp added
    have pair : (kind,slot)∈kinds.zipIdx:=inList
    have inKinds : kind∈kinds:=List.fst_mem_of_mem_zipIdx pair
    exact fresh kind inKinds _ rfl

theorem source_event_frame_after_tma (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState) (property : SourceEventFrameState state)
    (success : state.evalTma2D (geometry p) thread (memory p) O spec=.ok next) : SourceEventFrameState next:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p) O spec success
  intro event member
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((rfl | rfl | descriptorHere) | effect) | rfl
    · simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?]
    · simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?]
    · obtain ⟨raw,access,pointer,read,descriptorEq⟩:=MachineState.tensorMapRead_event_provenance state
        (geometry p) thread (memory p) spec map descriptor descriptorRead
      rw [descriptorHere,descriptorEq]
      simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant]
    · obtain ⟨operation,kind⟩:=MachineState.tma2DElements_effect_memory state (geometry p) thread (memory p) O spec map
        x.toInt y.toInt destination query effects data event effect
      exact source_event_frame_memory event operation kind
        (MachineState.tma2DElements_ownership state (geometry p) thread (memory p) O spec map
          x.toInt y.toInt destination query effects data event effect)
    · simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?]

theorem source_event_frame_after_multiply (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : SourceEventFrameState state) (valid : data.Valid state next (geometry p) thread (memory p) O) :
    SourceEventFrameState next:=by
  intro event member
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | operation | issue) | aRead) | bRead
  · exact property event old
  · rw [operation]
    simp [MachineState.WgmmaData.operation,SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?]
  · rw [issue]
    simp [MachineState.WgmmaData.issue,SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?]
  · obtain ⟨operation,kind⟩:=MachineState.readWgmmaA_memory_events state (geometry p) thread (memory p) O
      multiplySpec data.a valid.aInputs event aRead
    exact source_event_frame_memory event operation kind
      (MachineState.readWgmmaA_ownership state (geometry p) thread (memory p) O multiplySpec data.a valid.aInputs event aRead)
  · obtain ⟨i,here,rfl⟩:=List.mem_map.mp bRead
    simp [MachineState.wgmmaReadEvent,SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant]

#print axioms source_event_frame_memory
#print axioms source_event_frame_initial
#print axioms source_event_frame_of_events_equal
#print axioms source_event_frame_append
#print axioms source_event_frame_emit_kinds
#print axioms source_event_frame_after_tma
#print axioms source_event_frame_after_multiply
end HopperMatmul
