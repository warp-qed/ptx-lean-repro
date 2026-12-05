import Kernels.AmpereTiledMatmul.WitnessOriginFinalProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def threadNativeOrigins (p : Params) (thread : ThreadCoord (geometry p)) : List EventOrigin:=
  if tileInactive p thread p.m p.n then inactiveNativeOrigins ((geometry p).threadId thread)
  else activeNativeOrigins ((geometry p).threadId thread) (p.k.toNat/16)
def launchNativeOrigins (p : Params) : List EventOrigin:=
  (geometry p).threadCoords.flatMap (threadNativeOrigins p)

theorem thread_native_origins_nodup (p : Params) (thread : ThreadCoord (geometry p)) :
    (threadNativeOrigins p thread).Nodup := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [threadNativeOrigins,inactive,↓reduceIte]
  · exact active_native_origins_nodup _ _
  · exact inactive_native_origins_nodup _

theorem thread_native_origins_participant (p : Params) (thread : ThreadCoord (geometry p))
    (origin : EventOrigin) (member : origin∈threadNativeOrigins p thread) :
    origin.participant=.gpuThread ((geometry p).threadId thread) := by
  cases inactive : tileInactive p thread p.m p.n <;>
    simp only [threadNativeOrigins,inactive,↓reduceIte] at member
  · exact active_native_origins_participant _ _ origin member
  · exact inactive_native_origins_participant _ origin member

theorem threads_native_origins_nodup (p : Params) (threads : List (ThreadCoord (geometry p)))
    (unique : threads.Nodup) : (threads.flatMap (threadNativeOrigins p)).Nodup := by
  induction threads with
  | nil=>exact List.nodup_nil
  | cons thread rest ih=>
    obtain ⟨absent,restUnique⟩:=List.nodup_cons.mp unique
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨thread_native_origins_nodup p thread,ih restUnique,?_⟩
    intro origin first other remaining equal
    subst other
    obtain ⟨peer,peerMember,second⟩:=List.mem_flatMap.mp remaining
    have sameParticipant:=
      (thread_native_origins_participant p thread origin first).symm.trans
        (thread_native_origins_participant p peer origin second)
    have sameId:=Participant.gpuThread.inj sameParticipant
    have sameThread:= (geometry p).threadId_injective sameId
    subst peer
    exact absent peerMember

theorem observed_native_origins (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    nativeOrigins (observed p profile initial a b pre).events=launchNativeOrigins p := by
  let e:=observed p profile initial a b pre
  have native : nativeOrigins e.execution.events=launchNativeOrigins p:=by
    unfold ExecutionCandidate.events
    dsimp only [kernel]
    unfold nativeOrigins
    rw [List.filterMap_flatMap]
    apply congrArg (fun f : ThreadCoord (geometry p) → List EventOrigin=>(geometry p).threadCoords.flatMap f)
    funext thread
    exact execution_thread_native_origins p profile initial a b pre thread
  have observers : nativeOrigins e.observerEvents=[]:=by
    simp [ObservedExecution.observerEvents,nativeOrigins,List.filterMap_map,Function.comp_def,observerEvent,nativeOrigin]
  change nativeOrigins ([⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
    [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents)=_
  simp only [native_origins_append]
  change []++nativeOrigins e.execution.events++[]++nativeOrigins e.observerEvents=_
  rw [observers,native]
  simp only [List.nil_append,List.append_nil]

theorem observed_native_origins_nodup (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (nativeOrigins (observed p profile initial a b pre).events).Nodup := by
  rw [observed_native_origins]
  exact threads_native_origins_nodup p _ (geometry p).threadCoords_nodup

theorem native_origin_id_unique (g : ExecutionGraph SymbolicByte)
    (unique : (nativeOrigins g.events).Nodup) (x y : Nat) (origin : EventOrigin)
    (hx : (g.event? x).bind nativeOrigin=some origin)
    (hy : (g.event? y).bind nativeOrigin=some origin) : x=y := by
  have hpairs:=List.pairwise_filterMap.mp
    (show List.Pairwise (fun p q : EventOrigin=>p≠q) (g.events.filterMap nativeOrigin) from unique)
  cases hxe : g.event? x with
  | none=>simp [hxe] at hx
  | some ex=>
    cases hye : g.event? y with
    | none=>simp [hye] at hy
    | some ey=>
      simp only [hxe,Option.bind_some] at hx
      simp only [hye,Option.bind_some] at hy
      obtain ⟨hxb,hxval⟩:=List.getElem?_eq_some_iff.mp hxe
      obtain ⟨hyb,hyval⟩:=List.getElem?_eq_some_iff.mp hye
      by_contra different
      rcases Nat.lt_or_gt_of_ne different with less|greater
      · have bad:=hpairs.rel_getElem_of_lt hxb hyb less
        rw [hxval,hyval] at bad
        exact bad origin hx origin hy rfl
      · have bad:=hpairs.rel_getElem_of_lt hyb hxb greater
        rw [hyval,hxval] at bad
        exact bad origin hy origin hx rfl

theorem program_point_native_origin (g : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (found : g.programPoint id=some point) :
    (g.event? id).bind nativeOrigin=some (.program point) := by
  cases he : g.event? id with
  | none=>simp only [ExecutionGraph.programPoint,he,Option.bind_none,reduceCtorEq] at found
  | some event=>
    have ho : event.origin.programPoint=some point:=by
      simpa only [ExecutionGraph.programPoint,he,Option.bind_some,Event.programPoint] using found
    cases origin : event.origin <;>
      simp only [EventOrigin.programPoint,origin,reduceCtorEq] at ho
    cases ho
    simp only [he,Option.bind_some,nativeOrigin,origin]

theorem observed_program_points (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).uniqueProgramPoints := by
  intro x y point hx hy
  exact native_origin_id_unique _ (observed_native_origins_nodup p profile initial a b pre)
    x y (.program point) (program_point_native_origin _ x point hx) (program_point_native_origin _ y point hy)

theorem observed_async_origins (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).uniqueAsyncOrigins := by
  intro x y first last issuer clock agent slot hx hy hfirst hlast
  apply native_origin_id_unique ((observed p profile initial a b pre).toGraph rf co sc)
    (observed_native_origins_nodup p profile initial a b pre)
    x y (.asynchronous issuer clock agent slot)
  · simp only [hx,Option.bind_some,nativeOrigin,hfirst]
  · simp only [hy,Option.bind_some,nativeOrigin,hlast]

#print axioms observed_native_origins_nodup
#print axioms observed_program_points
#print axioms observed_async_origins
end AmpereTiledMatmul.Witness
