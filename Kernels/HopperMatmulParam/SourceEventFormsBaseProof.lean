import Kernels.HopperMatmulParam.RawExecutionProof
import Common.Proof.Execution.Collectives.WgmmaActualOperandRules
import Common.Proof.Execution.Collectives.TmaProgramEventRules
import Common.Proof.Execution.Collectives.WgmmaControlProjectionRules
import Common.Proof.Execution.Collectives.WgmmaReadOnlyRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Source-derived event forms of THIS kernel. This is only a proof
invariant; neither admission nor CandidateConstraints is modified. -/
def SourceEventForm (event : Event SymbolicByte) : Prop :=
  match event.kind with
  | .threadStart => ∃ point,event.origin = .program point ∧ point.instruction = 0 ∧ point.phase = 0
  | .memory operation => operation.write = none ∨ operation.attributes.semantics = .weak
  | .fence .. | .aliasFence | .ldMatrix .. | .mma16816 .. | .shuffle .. | .placementRead .. => False
  | .proxyFence fence => ∃ point, event.origin = .program point ∧ point.instruction = 10 ∧ fence.supportedFor point.thread
  | .asyncIssue record =>
      ∃ point,event.origin = .program point ∧ point.phase = 0 ∧
        (record.completion = .group .bulkCopy ∨ record.completion = .group .wgmma ∨
          ∃ address bytes, record.completion = .mbarrier address bytes)
  | .asyncCommit family => ∃ point,event.origin = .program point ∧ point.slot = 1 ∧ point.phase = 1 ∧ family = .wgmma
  | .asyncWait wait => ∃ point,event.origin = .program point ∧ point.slot = 1 ∧ point.phase = 1 ∧
      wait.family = .wgmma ∧ wait.pending = 0 ∧ wait.completion = .full
  | _ => True

def SourceEventForms (state : MachineState) : Prop := ∀ event ∈ state.events,SourceEventForm event

theorem source_forms_of_events_equal (first last : MachineState)
    (same : last.events = first.events) (forms : SourceEventForms first) : SourceEventForms last := by
  rw [SourceEventForms,same]
  exact forms

theorem source_forms_emit_kinds (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (kinds : List (EventKind SymbolicByte)) (forms : SourceEventForms state)
    (each : ∀ kind ∈ kinds, ∀ point : ProgramPoint, point.thread = (geometry p).threadId thread →
      SourceEventForm ⟨.program point,kind⟩) :
    SourceEventForms (state.emitKinds (geometry p) thread kinds) := by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact forms event old
  · obtain ⟨⟨kind,slot⟩,inKinds,rfl⟩ := List.mem_map.mp fresh
    exact each kind (List.fst_mem_of_mem_zipIdx inKinds) _ rfl

theorem source_forms_emit_memory (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (operation : MemoryOperation SymbolicByte) (forms : SourceEventForms state)
    (weak : operation.write = none ∨ operation.attributes.semantics = .weak) :
    SourceEventForms (state.emitMemory (geometry p) thread operation) := by
  intro event member
  rcases List.mem_append.mp member with old | fresh
  · exact forms event old
  · have equal := List.mem_singleton.mp fresh
    subst event
    exact weak

theorem source_form_memory (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (kind : event.kind = .memory operation)
    (weak : operation.write = none ∨ operation.attributes.semantics = .weak) : SourceEventForm event := by
  simpa only [SourceEventForm,kind] using weak

theorem source_tma_effect_write_weak
    (state : MachineState) (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (x y : Int) (destination : BitVec 64)
    {firstDataQuery : Nat} (query : Nat) (events : List (Event SymbolicByte))
    (success : state.tma2DElements (geometry p) thread (memory p initial) O spec map x y destination
      firstDataQuery = .ok (query,events))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event ∈ events) (memoryHere : event.memory? = some operation) :
    operation.write = none ∨ operation.attributes.semantics = .weak := by
  obtain ⟨element,q,reversed,n,piece,bound,step,here⟩ :=
    MachineState.tma2DElements_event_provenance state (geometry p) thread (memory p initial) O
      spec map x y destination query events success event member
  cases source : map.sourceByte x y (element%map.boxWidth) (element/map.boxWidth) with
  | none =>
    obtain ⟨actual,made,next,pieces⟩ :=
      MachineState.tmaElementStep_oob_provenance state (geometry p) thread (memory p initial) O
        spec map x y destination q n element reversed (piece::reversed) source step
    rw [(List.cons.inj pieces).1] at here
    have equal := List.mem_singleton.mp here
    subst event
    cases memoryHere
    exact Or.inr rfl
  | some sourceAddress =>
    obtain ⟨payload,readAccess,writeAccess,readPayload,readMade,writeMade,next,pieces⟩ :=
      MachineState.tmaElementStep_inbounds_provenance state (geometry p) thread (memory p initial) O
        spec map x y destination q n element sourceAddress reversed (piece::reversed) source step
    rw [(List.cons.inj pieces).1] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl
    · cases memoryHere
      exact Or.inl rfl
    · cases memoryHere
      exact Or.inr rfl

theorem source_forms_after_tma
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (spec : Tma2DInstruction) (state next : MachineState) (forms : SourceEventForms state)
    (success : state.evalTma2D (geometry p) thread (memory p initial) O spec = .ok next) :
    SourceEventForms next := by
  obtain ⟨map,barrier,descriptor,effects,query,x,y,destination,firstDataQuery,
    mapRead,descriptorRead,data,events,queries⟩ :=
    MachineState.evalTma2D_event_provenance state next (geometry p) thread (memory p initial) O spec success
  obtain ⟨raw,access,pointer,read,descriptorEq⟩ :=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  intro event member
  rw [events] at member
  rcases List.mem_append.mp member with old | fresh
  · exact forms event old
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with ((issue | descriptorIssue | descriptorEvent) | effect) | completion
    · subst event
      exact ⟨_,rfl,rfl,Or.inr (Or.inr ⟨_,_,rfl⟩)⟩
    · subst event
      exact ⟨_,rfl,rfl,Or.inl rfl⟩
    · subst event
      rw [descriptorEq]
      exact Or.inl rfl
    · obtain ⟨operation,kind⟩ := MachineState.tma2DElements_effect_memory state (geometry p) thread
        (memory p initial) O spec map x y destination query effects data event effect
      exact source_form_memory event operation kind
        (source_tma_effect_write_weak state p initial thread O spec map x y destination query effects data
          event operation effect (by simp only [Event.memory?,kind]))
    · subst event
      trivial

theorem source_forms_after_multiply
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (state next : MachineState) (data : MachineState.WgmmaData multiplySpec)
    (forms : SourceEventForms state)
    (valid : data.Valid state next (geometry p) thread (memory p initial) O) :
    SourceEventForms next := by
  intro event member
  rw [valid.nextState,data.emitted_events] at member
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((old | (operation | issue)) | a) | b
  · exact forms event old
  · subst event
    trivial
  · subst event
    exact ⟨_,rfl,rfl,Or.inr (Or.inl rfl)⟩
  · obtain ⟨operation,kind⟩ := MachineState.readWgmmaA_memory_events state (geometry p) thread
      (memory p initial) O multiplySpec data.a valid.aInputs event a
    exact source_form_memory event operation kind (Or.inl
      (MachineState.readWgmmaA_no_writes state (geometry p) thread (memory p initial) O multiplySpec
        data.a valid.aInputs event a operation (by simp only [Event.memory?,kind])))
  · obtain ⟨piece,here,rfl⟩ := List.mem_map.mp b
    exact Or.inl rfl

#print axioms source_forms_after_tma
#print axioms source_forms_after_multiply
end HopperMatmulParam
