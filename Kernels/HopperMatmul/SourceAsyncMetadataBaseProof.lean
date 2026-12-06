import Kernels.HopperMatmul.SourceIdentityOutputProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Actual Hopper source control metadata needed by BC generators. Other
kernels may issue cp.async; this predicate is never a model admission rule. -/
def SourceAsyncMetadata (event : Event SymbolicByte) : Prop:=
  match event.origin with
  | .program point=>match event.kind with
    | .asyncIssue record=>point.phase=0 ∧ record.completion≠.group .copy
    | .asyncCommit family=>point.phase=1 ∧ family=.wgmma
    | .asyncWait wait=>point.phase=1 ∧ wait.family=.wgmma
    | _=>True
  | _=>True

def SourceAsyncMetadataState (state : MachineState) : Prop:=
  ∀ event∈state.events,SourceAsyncMetadata event

theorem source_metadata_of_no_program (event : Event SymbolicByte) (none : event.programPoint=none) :
    SourceAsyncMetadata event:=by
  cases origin : event.origin <;> simp_all [Event.programPoint,EventOrigin.programPoint,SourceAsyncMetadata]

theorem source_metadata_initial (p : Params) (thread : ThreadCoord (geometry p)) :
    SourceAsyncMetadataState (MachineState.initial (geometry p) thread):=by
  intro event member
  change event∈[_] at member
  rw [List.mem_singleton.mp member]
  trivial

theorem source_metadata_of_events_equal (first last : MachineState) (equal : last.events=first.events)
    (property : SourceAsyncMetadataState first) : SourceAsyncMetadataState last:=by
  simpa only [SourceAsyncMetadataState,equal] using property

theorem source_metadata_after_tma (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState) (property : SourceAsyncMetadataState state)
    (success : state.evalTma2D (geometry p) thread (memory p) O spec=.ok next) :
    SourceAsyncMetadataState next:=by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    mapRead,xRead,yRead,destinationRead,barrierRead,descriptorRead,data,events,queries⟩:=
    MachineState.evalTma2D_inputs_and_data_provenance state next (geometry p) thread (memory p) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩:=MachineState.tensorMapRead_event_provenance state (geometry p) thread
    (memory p) spec map descriptor descriptorRead
  intro event member
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((rfl | rfl | rfl) | effect) | rfl
    · simp [SourceAsyncMetadata]
    · simp [SourceAsyncMetadata]
    · rw [descriptorEq];trivial
    · exact source_metadata_of_no_program event
        (MachineState.tma2DElements_no_program state (geometry p) thread (memory p) O spec map x.toInt y.toInt destination
          query effects data event effect)
    · trivial

theorem source_metadata_after_multiply (p : Params) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (property : SourceAsyncMetadataState state) (valid : data.Valid state next (geometry p) thread (memory p) O) :
    SourceAsyncMetadataState next:=by
  intro event member
  cases origin : event.origin with
  | asynchronous issuer instruction agent slot=>simp [SourceAsyncMetadata,origin]
  | observer launch address=>simp [SourceAsyncMetadata,origin]
  | boundary launch=>simp [SourceAsyncMetadata,origin]
  | program point=>
    rcases data.program_events state next (geometry p) thread (memory p) O valid event member point origin with
      old | operation | issue
    · exact property event old
    · rw [operation];trivial
    · rw [issue]
      simp [MachineState.WgmmaData.issue,SourceAsyncMetadata]

#print axioms source_metadata_of_no_program
#print axioms source_metadata_initial
#print axioms source_metadata_of_events_equal
#print axioms source_metadata_after_tma
#print axioms source_metadata_after_multiply
end HopperMatmul
