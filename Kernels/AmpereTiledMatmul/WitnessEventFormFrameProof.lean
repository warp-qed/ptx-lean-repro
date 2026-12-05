import Kernels.AmpereTiledMatmul.WitnessOriginGlobalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- A derived inventory of this kernel's actual event forms. This predicate
is ONLY a proof aid and is never used as a model acceptance condition. -/

def sourceAsyncMemoryForm (origin : EventOrigin) (operation : MemoryOperation SymbolicByte) : Prop:=
  match origin with
  | .asynchronous _ _ agent slot=>agent=0 ∧
      ((operation.kind=.load ∧ slot=0) ∨ (operation.kind=.store ∧ slot=1))
  | _=>True

def sourceEventKind (event : Event SymbolicByte) : Prop:=
  match event.kind with
  | .memory operation=>operation.attributes.proxy=.generic ∧
      ((operation.kind=.load ∧ operation.write=none) ∨
       (operation.kind=.store ∧ operation.read=none)) ∧ sourceAsyncMemoryForm event.origin operation
  | .asyncIssue record=>record.completion=.group .copy ∧
      ∃ point,event.origin=.program point ∧ record.identity=⟨point.thread,point.instruction,0⟩ ∧
        point.slot=0 ∧ point.phase=0
  | .asyncCommit family=>family=.copy
  | .asyncWait wait=>wait.family=.copy
  | .barrierArrive _ | .barrierReturn _ | .ldMatrix _ | .mma16816 _ |
      .threadStart | .threadExit | .boundary _=>True
  | _=>False

def SourceEventForm (event : Event SymbolicByte) : Prop:=
  event.ownershipOK ∧ event.hasRelease=false ∧ sourceEventKind event
def SourceEvents (events : List (Event SymbolicByte)) : Prop:=
  ∀ event,event∈events → SourceEventForm event

theorem source_events_nil : SourceEvents [] := by
  intro event member
  exact False.elim (List.not_mem_nil member)

theorem source_events_append (first second : List (Event SymbolicByte)) :
    SourceEvents (first++second) ↔ SourceEvents first ∧ SourceEvents second := by
  constructor
  · intro all
    exact ⟨fun event member=>all event (List.mem_append_left _ member),
      fun event member=>all event (List.mem_append_right _ member)⟩
  · rintro ⟨firstForm,secondForm⟩ event member
    rcases List.mem_append.mp member with left|right
    · exact firstForm event left
    · exact secondForm event right

theorem copy_source_events (issuer : ThreadId) (clock : Nat)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) :
    SourceEvents (cpAsyncEvents issuer clock read write) := by
  cases read <;> simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,cpAsyncEvents,
    Event.ownershipOK,Event.memory?,Event.hasRelease,EventOrigin.participant]

theorem publication_source_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : SourceEvents s.events) :
    SourceEvents (copyPublished p thread s).events := by
  rw [publication_actual_events]
  apply (source_events_append _ _).mpr
  refine ⟨old,?_⟩
  simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,
    Event.ownershipOK,Event.memory?,Event.hasRelease]

theorem matrix_load_source_events {spec : LdMatrixInstruction}
    (data : MachineState.LdMatrixData spec) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (old : SourceEvents s.events) :
    SourceEvents (data.next s geometry thread).events := by
  rw [data.emitted_events]
  apply (source_events_append _ _).mpr
  refine ⟨(source_events_append _ _).mpr ⟨old,?_⟩,?_⟩
  · simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,MachineState.LdMatrixData.controlEvent,
      Event.ownershipOK,Event.memory?,Event.hasRelease]
  · intro event member
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp member
    simp [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,MachineState.LdMatrixData.readEvent,
      Event.ownershipOK,Event.memory?,Event.hasRelease,EventOrigin.participant]

theorem mma_next_source_events (data : MachineState.MmaData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (spec : Mma16816Instruction)
    (old : SourceEvents s.events) :
    SourceEvents (data.next s geometry thread spec).events := by
  rw [data.emitted_event]
  apply (source_events_append _ _).mpr
  refine ⟨old,?_⟩
  simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]

theorem tail_source_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) (old : SourceEvents s.events) :
    SourceEvents (tailPrefix p thread s a b counter 4).events := by
  change SourceEvents (s.events++[_,_])
  apply (source_events_append _ _).mpr
  refine ⟨old,?_⟩
  simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]

theorem store_next_source_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (access : MemoryAccess SymbolicByte) (old : SourceEvents s.events) :
    SourceEvents (storeNext p thread s access).events := by
  change SourceEvents (s.events++[_])
  apply (source_events_append _ _).mpr
  refine ⟨old,?_⟩
  simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease,
    EventOrigin.participant]

theorem exit_source_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : SourceEvents s.events) :
    SourceEvents (exitResult p thread s).events := by
  change SourceEvents (s.events++[_])
  apply (source_events_append _ _).mpr
  refine ⟨old,?_⟩
  simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]

theorem parameter_result_source_events (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (size : encoded.size=slotSize slot) (old : SourceEvents s.events) :
    SourceEvents (parameterResult p thread s slot value encoded size).events := by
  change SourceEvents (s.events++[_])
  apply (source_events_append _ _).mpr
  refine ⟨old,?_⟩
  simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease,
    EventOrigin.participant]

theorem parameter_prefix_source_events (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤6 → SourceEvents (parameterPrefix p thread answers count).events := by
  intro count bound
  induction count with
  | zero=>
    simp [parameterPrefix,MachineState.initial,SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,
      Event.ownershipOK,Event.memory?,Event.hasRelease]
  | succ count ih=>
    have active : count<6:=by omega
    simp only [parameterPrefix,active,↓reduceDIte]
    exact parameter_result_source_events p thread _ _ _ _ _ (ih (by omega))

theorem entry_source_events (p : Params) (thread : ThreadCoord (geometry p)) :
    SourceEvents (entry p thread).events := by
  let s6:=start p thread
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  change SourceEvents (sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29).events
  rw [shared,copies,tile]
  exact parameter_prefix_source_events p thread (answers p) 6 (by decide)

theorem inactive_final_source_events (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    SourceEvents (runState p profile thread tail 21).events := by
  rw [actual_inactive_exit p profile thread tail inactive]
  apply exit_source_events
  rw [(dispatch_frame p thread p.m p.n (start p thread)).2.2.1]
  exact parameter_prefix_source_events p thread (answers p) 6 (by decide)

#print axioms copy_source_events
#print axioms matrix_load_source_events
#print axioms entry_source_events
#print axioms inactive_final_source_events
end AmpereTiledMatmul.Witness
