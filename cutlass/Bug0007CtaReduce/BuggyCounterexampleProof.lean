import Common.Proof.Relations.CausalityAbsenceRules
import cutlass.Bug0007CtaReduce.SourceProof
import cutlass.Bug0007CtaReduce.BuggyTraceProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
open scoped BigOperators
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

-- ============================================================================
-- 1. Counterexample observed output and graph
-- ============================================================================

noncomputable def counterObserved : PhysicalByte → SymbolicByte
  | ⟨2, off⟩ =>
    if off < 256 then
      realBytes .f32 (if off / 4 < 32 then 32 else 0) ⟨off % 4, Nat.mod_lt _ (by decide)⟩
    else counterInitial ⟨2, off⟩
  | ⟨3, off⟩ =>
    if off < 256 then
      realBytes .f32 64 ⟨off % 4, Nat.mod_lt _ (by decide)⟩
    else counterInitial ⟨3, off⟩
  | b => counterInitial b

noncomputable def buggyObserved :
    ObservedExecution (buggyKernel demoParams defaultProfile counterInitial) where
  execution := buggyCandidate
  domain := observationDomain demoParams demo_noWrap demo_disjoint
  observed := counterObserved

noncomputable def buggyBaseGraph : ExecutionGraph SymbolicByte :=
  buggyObserved.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)

-- ============================================================================
-- 2. ThreadId geometry helpers and event-driven global rank
-- ============================================================================

def tidOfThreadId (tid : ThreadId) : Nat :=
  32 * tid.warp + tid.lane.val

theorem tidOfThreadId_thread (t : Tid) : tidOfThreadId (thread t) = t.val := by
  have ht := t.isLt
  simp [tidOfThreadId, thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear]
  omega

theorem thread_injective {t1 t2 : Tid} (h : thread t1 = thread t2) : t1 = t2 := by
  apply Fin.ext
  have h1 := tidOfThreadId_thread t1
  have h2 := tidOfThreadId_thread t2
  rw [← h1, ← h2, h]

theorem thread_cta (t : Tid) : (thread t).cta = cta0 := by
  simp [thread, geometry, coord, LaunchGeometry.threadId, LaunchGeometry.clusterRank, Coord3.linear, cta0]

theorem thread_launch (t : Tid) : (thread t).launch = geometry.launch := by
  rfl

theorem thread_warp (t : Tid) : (thread t).warp = t.val / 32 := by
  have ht := t.isLt
  simp [thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear]

theorem thread_lane (t : Tid) : (thread t).lane.val = t.val % 32 := by
  have ht := t.isLt
  simp [thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear]

theorem thread_mem_geometry (t : Tid) : thread t ∈ geometry.threads := by
  change geometry.threadId (coord t) ∈ geometry.threadCoords.map geometry.threadId
  exact List.mem_map.mpr ⟨coord t, geometry.threadCoord_mem (coord t), rfl⟩

theorem mem_geometry_threads_iff (tid : ThreadId) :
    tid ∈ geometry.threads ↔ ∃ t : Tid, tid = thread t := by
  simp only [LaunchGeometry.threads, List.mem_map]
  constructor
  · rintro ⟨th, _, rfl⟩
    refine ⟨th.localThread.x, ?_⟩
    rw [← coord_localX th]
    rfl
  · rintro ⟨t, rfl⟩
    exact ⟨coord t, geometry.threadCoord_mem (coord t), rfl⟩

def evRank (ev : Event SymbolicByte) : Nat :=
  match ev.origin with
  | .boundary _ =>
    match ev.kind with
    | .boundary .kernelStart => 0
    | _ => 2000
  | .observer _ _ => 2100
  | .asynchronous _ _ _ _ => 0
  | .program p =>
    let t := tidOfThreadId p.thread
    let b0 := if t % 32 = 0 then 49 else 44
    let b1 := if t % 32 = 0 then 92 else 82
    if p.instruction < b0 then 100 + p.instruction
    else if p.instruction = b0 then if p.phase = 0 then 200 else 300
    else if p.instruction < b1 then (if 32 ≤ t then 400 else 600) + p.instruction
    else if p.instruction = b1 then if p.phase = 0 then 800 else 900
    else 1000 + p.instruction

def idRank (g : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match g.event? id with
  | some ev => evRank ev
  | none => 0

def counterBarrierGen (g : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match g.event? id with
  | some ev =>
    match ev.origin with
    | .program p =>
      let b0 := if tidOfThreadId p.thread % 32 = 0 then 49 else 44
      if p.instruction = b0 then 0 else 1
    | _ => 0
  | none => 0

def counterShuffleGen (g : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match g.event? id with
  | some ev =>
    match ev.origin with
    | .program p =>
      let s1 := if tidOfThreadId p.thread % 32 = 0 then 0 else 5
      if p.instruction = 15 then 0
      else if p.instruction = 20 then 1
      else if p.instruction = 25 then 2
      else if p.instruction = 30 then 3
      else if p.instruction = 35 then 4
      else if p.instruction = 55 - s1 then 5
      else if p.instruction = 66 - s1 then 6
      else if p.instruction = 70 - s1 then 7
      else if p.instruction = 74 - s1 then 8
      else if p.instruction = 78 - s1 then 9
      else if p.instruction = 82 - s1 then 10
      else 11
    | _ => 0
  | none => 0

noncomputable def rankedCo (g : ExecutionGraph SymbolicByte) (byte : PhysicalByte)
    (source target : WriteSource) : Prop :=
  (∃ v, g.toByteGraph.sourceValue byte source v) ∧
  (∃ w v, target = .event w ∧ g.toByteGraph.writes w byte v) ∧
  match source, target with
  | .initial, .event _ => True
  | .event w1, .event w2 => idRank g w1 < idRank g w2
  | _, .initial => False

noncomputable def rankedRf (g : ExecutionGraph SymbolicByte) (byte : PhysicalByte)
    (source : WriteSource) (read : Nat) : Prop :=
  g.toByteGraph.readsByte read byte ∧
  (∃ v, g.toByteGraph.sourceValue byte source v) ∧
  match source with
  | .initial => ∀ w v, g.toByteGraph.writes w byte v → idRank g read < idRank g w
  | .event w =>
      idRank g w < idRank g read ∧
      ∀ w' v', g.toByteGraph.writes w' byte v' → idRank g w' < idRank g read → idRank g w' ≤ idRank g w

noncomputable def buggyWitness : ConsistencyWitness where
  hardware := .empty
  rf := rankedRf buggyBaseGraph
  co := rankedCo buggyBaseGraph
  sc := fun _ _ => False
  barriers := ⟨counterBarrierGen buggyBaseGraph⟩
  mbarriers := ExecutionGraph.emptyMBarrierMatching
  shuffles := ⟨counterShuffleGen buggyBaseGraph⟩
  mma := ⟨fun _ => 0⟩
  ldMatrix := ⟨fun _ => 0⟩
  wgmma := ⟨fun _ => 0⟩
  wgmmaControls := ⟨fun _ => 0⟩

noncomputable def buggyGraph : ExecutionGraph SymbolicByte :=
  buggyWitness.graph buggyObserved

-- ============================================================================
-- 3. Graph event decomposition and BuggyEventForm
-- ============================================================================

theorem geometry_threadCoords_eq :
    geometry.threadCoords = (List.finRange 64).map coord := by
  decide

theorem buggyObserved_events_mem (ev : Event SymbolicByte) :
    ev ∈ buggyObserved.events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      (∃ t : Tid, ev ∈ buggyThreadEvents t) ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ buggyObserved.observerEvents := by
  dsimp only [ObservedExecution.events, ExecutionCandidate.events, buggyObserved, buggyKernel]
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, geometry_threadCoords_eq,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (((h | ⟨th, ⟨t, rfl⟩, hev⟩) | h) | hobs)
    · exact Or.inl h
    · change ev ∈ buggyCandidate.threadEvents (coord t) at hev
      rw [buggy_threadEvents_eq t] at hev
      exact Or.inr (Or.inl ⟨t, hev⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr hobs))
  · rintro (h | ⟨t, hev⟩ | h | hobs)
    · exact Or.inl (Or.inl (Or.inl h))
    · rw [← buggy_threadEvents_eq t] at hev
      change ev ∈ buggyCandidate.threadEvents (coord t) at hev
      exact Or.inl (Or.inl (Or.inr ⟨coord t, ⟨t, rfl⟩, hev⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr hobs

def BuggyEventForm (ev : Event SymbolicByte) : Prop :=
  ev.ownershipOK ∧
  (match ev.origin with | .asynchronous _ _ _ _ => False | _ => True) ∧
  (match ev.kind with
   | .memory m =>
     (m.kind = .load ∨ m.kind = .store) ∧
     (m.attributes.semantics = .weak ∨ m.attributes.semantics = .relaxed) ∧
     m.attributes.proxy = .generic
   | .shuffle _ | .threadStart | .threadExit | .boundary _ => True
   | .barrierArrive u | .barrierReturn u => u = ⟨1, some 64, true⟩
   | _ => False) ∧
  (match ev.origin with
   | .program p =>
     ∃ t : Tid, p.thread = thread t ∧ ev ∈ buggyThreadEvents t ∧
       p.instruction ≤ 120 ∧ p.phase ≤ 1 ∧
       (p.phase = 1 → p.instruction = (if isWarpLeader t then 49 else 44) ∨
         p.instruction = (if isWarpLeader t then 92 else 82))
   | _ => True)

theorem buggy_all_events_form (id : Nat) (ev : Event SymbolicByte)
    (h : buggyBaseGraph.event? id = some ev) : BuggyEventForm ev := by
  have hmem := (buggyObserved_events_mem ev).mp (List.mem_of_getElem? h)
  rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
  · subst hstart; simp [BuggyEventForm, Event.ownershipOK, Event.memory?, EventOrigin.participant]
  · have hmem_orig : ev ∈ buggyThreadEvents t := ht
    simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
      buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hst0) |
      (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hst1)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    all_goals
      try (cases hl : isWarpLeader t <;> simp [hl] at hst0 <;> subst hst0)
      try (cases hl : isWarpLeader t <;> simp [hl] at hst1 <;> subst hst1)
      refine ⟨by simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, startEvent, memLoadEvent, memStoreEvent,
        shflBflyEvent, shflIdxEvent, barArriveEvent, barReturnEvent, exitEvent], trivial, ?_, t, rfl, hmem_orig,
        by dsimp [startEvent, memLoadEvent, memStoreEvent, shflBflyEvent, shflIdxEvent,
          barArriveEvent, barReturnEvent, exitEvent]; (try split_ifs) <;> omega,
        by dsimp [startEvent, memLoadEvent, memStoreEvent, shflBflyEvent, shflIdxEvent,
          barArriveEvent, barReturnEvent, exitEvent]; omega, ?_⟩
      · first
        | exact trivial
        | exact rfl
        | exact ⟨Or.inl rfl, Or.inl rfl, rfl⟩
        | exact ⟨Or.inr rfl, Or.inl rfl, rfl⟩
      · first
        | (intro hp; simp at hp; done)
        | (intro _; exact Or.inl rfl)
        | (intro _; exact Or.inr rfl)
  · subst hend; simp [BuggyEventForm, Event.ownershipOK, Event.memory?, EventOrigin.participant]
  · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
    rcases hobs with ⟨site, _, rfl⟩
    exact ⟨by simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent], trivial, ⟨Or.inl rfl, Or.inr rfl, rfl⟩, trivial⟩

-- Absent protocol fields on buggyBaseGraph (and hence buggyGraph)
section AbsentProtocols

private theorem buggy_no_mbarrier (id : Nat) : buggyGraph.mbarrier? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.mbarrier?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.mbarrier?]

private theorem buggy_no_asyncIssue (id : Nat) : buggyGraph.asyncIssue? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.asyncIssue?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.asyncIssue?]

private theorem buggy_no_asyncWait (id : Nat) : buggyGraph.asyncWait? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.asyncWait?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.asyncWait?]

private theorem buggy_no_mma (id : Nat) : buggyGraph.mma16816? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.mma16816?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.mma16816?]

private theorem buggy_no_ldMatrix (id : Nat) : buggyGraph.ldMatrix? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.ldMatrix?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.ldMatrix?]

private theorem buggy_no_wgmmaIssue (id : Nat) : buggyGraph.wgmmaIssue? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.wgmmaIssue?]

private theorem buggy_no_wgmmaControl (id : Nat) : buggyGraph.wgmmaControl? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.wgmmaControl?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.wgmmaControl?]

private theorem buggy_no_proxyFence (id : Nat) : buggyGraph.proxyFence? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.proxyFence?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.proxyFence?]

private theorem buggy_no_placementRead (id : Nat) : buggyGraph.placementRead? id = none := by
  cases he : buggyGraph.event? id with
  | none => simp [ExecutionGraph.placementRead?, he]
  | some ev =>
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [BuggyEventForm, ExecutionGraph.placementRead?]

private theorem buggy_no_release (id : Nat) (ev : Event SymbolicByte)
    (he : buggyGraph.event? id = some ev) : ev.hasRelease = false := by
  have hf := buggy_all_events_form id ev he
  rcases ev with ⟨orig, kind⟩
  cases kind with
  | memory m =>
    have hm := hf.2.2.1
    rcases hm.2.1 with h | h <;> simp [Event.hasRelease, h]
  | _ => simp_all [BuggyEventForm, Event.hasRelease]

private theorem buggy_no_acquire (id : Nat) (ev : Event SymbolicByte)
    (he : buggyGraph.event? id = some ev) : ev.hasAcquire = false := by
  have hf := buggy_all_events_form id ev he
  rcases ev with ⟨orig, kind⟩
  cases kind with
  | memory m =>
    have hm := hf.2.2.1
    rcases hm.2.1 with h | h <;> simp [Event.hasAcquire, h]
  | _ => simp_all [BuggyEventForm, Event.hasAcquire]

private theorem buggy_no_sc (id : Nat) : ¬buggyGraph.isSC id := by
  rintro ⟨ev, he, fsc⟩
  have hf := buggy_all_events_form id ev he
  rcases fsc with ⟨s, hs⟩
  simp [BuggyEventForm, hs] at hf

private theorem buggy_no_rmw (id : Nat) : ¬buggyGraph.toByteGraph.rmw id := by
  rintro ⟨m, hm, hrmw⟩
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hm
  cases he : buggyGraph.event? id with
  | none => simp [he] at hm
  | some ev =>
    simp only [he, Option.bind_some] at hm
    have hf := buggy_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases kind with
    | memory op =>
      simp only [Event.memory?, Option.some.injEq] at hm
      subst op
      rcases hf.2.2.1 with ⟨hk | hk, _⟩ <;> simp [MemoryOperation.isRMW, hk] at hrmw
    | _ => simp [Event.memory?] at hm

private theorem buggy_no_asyncOrigin (id : Nat) (ev : Event SymbolicByte)
    (he : buggyGraph.event? id = some ev) :
    ∀ t inst ag sl, ev.origin ≠ .asynchronous t inst ag sl := by
  intro t inst ag sl h
  have hf := buggy_all_events_form id ev he
  simp [BuggyEventForm, h] at hf

private theorem buggy_no_proxyKind (id : Nat) (ev : Event SymbolicByte)
    (he : buggyGraph.event? id = some ev) (f : ProxyFence) : ev.kind ≠ .proxyFence f := by
  intro h
  have hf := buggy_all_events_form id ev he
  simp [BuggyEventForm, h] at hf

end AbsentProtocols

-- ============================================================================
-- 4. Unique program points & event existence helpers
-- ============================================================================

private theorem programPoint_key_nodup (leader : Bool) :
    (let s1 := if leader then 0 else 5
     let pre := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (10, 0),
       (15, 0), (20, 0), (25, 0), (30, 0), (35, 0)] ++
       (if leader then [(45, 0)] else [])
     let b0 := if leader then 49 else 44
     let mid := [(b0, 0), (b0, 1), (b0 + 1, 0), (b0 + 2, 0), (b0 + 6, 0), (b0 + 12, 0),
       (64 - s1, 0), (66 - s1, 0), (70 - s1, 0), (74 - s1, 0), (78 - s1, 0), (82 - s1, 0)] ++
       (if leader then [(90, 0)] else [])
     let b1 := if leader then 92 else 82
     let post := [(b1, 0), (b1, 1), (b1 + 1, 0), (b1 + 2, 0), (b1 + 8, 0), (b1 + 13, 0), (b1 + 14, 0)]
     pre ++ mid ++ post).Nodup := by
  cases leader <;> decide

private def pointKey (p : ProgramPoint) : Nat × Nat := (p.instruction, p.phase)

private theorem buggyThreadEvents_filterMap_key (t : Tid) :
    ((buggyThreadEvents t).filterMap Event.programPoint).map pointKey =
      (let s1 := if isWarpLeader t then 0 else 5
       let pre := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (10, 0),
         (15, 0), (20, 0), (25, 0), (30, 0), (35, 0)] ++
         (if isWarpLeader t then [(45, 0)] else [])
       let b0 := if isWarpLeader t then 49 else 44
       let mid := [(b0, 0), (b0, 1), (b0 + 1, 0), (b0 + 2, 0), (b0 + 6, 0), (b0 + 12, 0),
         (64 - s1, 0), (66 - s1, 0), (70 - s1, 0), (74 - s1, 0), (78 - s1, 0), (82 - s1, 0)] ++
         (if isWarpLeader t then [(90, 0)] else [])
       let b1 := if isWarpLeader t then 92 else 82
       let post := [(b1, 0), (b1, 1), (b1 + 1, 0), (b1 + 2, 0), (b1 + 8, 0), (b1 + 13, 0), (b1 + 14, 0)]
       pre ++ mid ++ post) := by
  by_cases hl : isWarpLeader t = true <;>
    simp [hl, buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
      buggyPostBar1Events, buggyRound0BflyEvents, startEvent, memLoadEvent,
      memStoreEvent, shflBflyEvent, shflIdxEvent, barArriveEvent, barReturnEvent,
      exitEvent, Event.programPoint, EventOrigin.programPoint, pointKey]

private theorem buggyThreadEvents_programPoint_nodup (t : Tid) :
    ((buggyThreadEvents t).filterMap Event.programPoint).Nodup := by
  have hnd : (((buggyThreadEvents t).filterMap Event.programPoint).map pointKey).Nodup := by
    rw [buggyThreadEvents_filterMap_key t]
    exact programPoint_key_nodup (isWarpLeader t)
  exact List.Nodup.of_map pointKey hnd

private theorem buggyThreadEvents_programPoint_thread (t : Tid) (p : ProgramPoint)
    (hp : p ∈ (buggyThreadEvents t).filterMap Event.programPoint) : p.thread = thread t := by
  simp only [List.mem_filterMap] at hp
  rcases hp with ⟨ev, hev, hpe⟩
  have hmem := hev
  simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
    buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hev
  rcases hev with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hst0) |
    (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hst1)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
  all_goals
    try (cases hl : isWarpLeader t <;> simp [hl] at hst0 <;> subst hst0)
    try (cases hl : isWarpLeader t <;> simp [hl] at hst1 <;> subst hst1)
    simp [Event.programPoint, EventOrigin.programPoint, startEvent, memLoadEvent,
      memStoreEvent, shflBflyEvent, shflIdxEvent, barArriveEvent, barReturnEvent, exitEvent] at hpe
    subst hpe; rfl

theorem buggy_programPoints : buggyGraph.uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  have hflat : buggyGraph.events.filterMap Event.programPoint =
      (List.finRange 64).flatMap fun t => (buggyThreadEvents t).filterMap Event.programPoint := by
    have hobs : buggyObserved.observerEvents.filterMap Event.programPoint = [] := by
      simp [ObservedExecution.observerEvents, List.filterMap_eq_nil_iff, observerEvent,
        Event.programPoint, EventOrigin.programPoint]
    dsimp only [buggyGraph, buggyWitness, ConsistencyWitness.graph, ObservedExecution.toGraph,
      ObservedExecution.events, ExecutionCandidate.events]
    rw [List.filterMap_append, hobs, List.append_nil]
    dsimp only [buggyObserved, buggyKernel]
    rw [List.filterMap_append, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, Event.programPoint, EventOrigin.programPoint,
      List.nil_append, List.append_nil]
    rw [List.filterMap_flatMap, geometry_threadCoords_eq, List.flatMap_map]
    refine congrArg (List.flatMap · (List.finRange 64)) (funext fun t => ?_)
    exact congrArg (List.filterMap Event.programPoint) (buggy_threadEvents_eq t)
  rw [hflat, List.nodup_flatMap]
  refine ⟨fun t _ => buggyThreadEvents_programPoint_nodup t, ?_⟩
  refine (List.nodup_finRange 64).imp ?_
  intro t1 t2 hne p hp1 hp2
  have ht1 := buggyThreadEvents_programPoint_thread t1 p hp1
  have ht2 := buggyThreadEvents_programPoint_thread t2 p hp2
  exact hne (thread_injective (ht1.symm.trans ht2))

theorem buggy_event_of_thread_mem (t : Tid) (ev : Event SymbolicByte)
    (hev : ev ∈ buggyThreadEvents t) :
    ∃ id, buggyGraph.event? id = some ev :=
  List.mem_iff_getElem?.mp ((buggyObserved_events_mem ev).mpr (Or.inr (Or.inl ⟨t, hev⟩)))

-- ============================================================================
-- 5. Barrier & Shuffle Protocols
-- ============================================================================

private theorem counterBarrierGen_bar0_eq {id : Nat} {t : Tid} {p : Nat}
    (he : buggyGraph.event? id = some (⟨.program ⟨thread t, if isWarpLeader t then 49 else 44, p, p⟩,
      if p = 0 then .barrierArrive ⟨1, some 64, true⟩ else .barrierReturn ⟨1, some 64, true⟩⟩)) :
    counterBarrierGen buggyBaseGraph id = 0 := by
  simp only [counterBarrierGen, show buggyBaseGraph.event? id = some _ from he, tidOfThreadId_thread]
  by_cases hl : isWarpLeader t = true <;> simp [hl, isWarpLeader]

private theorem counterBarrierGen_bar1_eq {id : Nat} {t : Tid} {p : Nat}
    (he : buggyGraph.event? id = some (⟨.program ⟨thread t, if isWarpLeader t then 92 else 82, p, p⟩,
      if p = 0 then .barrierArrive ⟨1, some 64, true⟩ else .barrierReturn ⟨1, some 64, true⟩⟩)) :
    counterBarrierGen buggyBaseGraph id = 1 := by
  simp only [counterBarrierGen, show buggyBaseGraph.event? id = some _ from he, tidOfThreadId_thread]
  by_cases hl : isWarpLeader t = true
  · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
    simp [hl, hm]
  · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
    simp [hl, hm]

private theorem buggy_barrierArrival_cases (id : Nat) (p : ProgramPoint) (use : BarrierUse)
    (h : buggyGraph.barrierArrival? id = some (p, use)) :
    ∃ t : Tid, p.thread = thread t ∧ use = ⟨1, some 64, true⟩ ∧ p.slot = 0 ∧ p.phase = 0 ∧
      ((p.instruction = (if isWarpLeader t then 49 else 44) ∧
          counterBarrierGen buggyBaseGraph id = 0 ∧
          buggyGraph.event? id = some (barArriveEvent t (if isWarpLeader t then 49 else 44))) ∨
       (p.instruction = (if isWarpLeader t then 92 else 82) ∧
          counterBarrierGen buggyBaseGraph id = 1 ∧
          buggyGraph.event? id = some (barArriveEvent t (if isWarpLeader t then 92 else 82)))) := by
  obtain ⟨ev, he, ho, hk⟩ := ExecutionGraph.arrival_info buggyGraph id p use h
  have hf := buggy_all_events_form id ev he
  simp only [BuggyEventForm, ho] at hf
  rcases hf.2.2.2 with ⟨t, hthread, hmem, _⟩
  refine ⟨t, hthread, ?_⟩
  simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
    buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hst0) |
    (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hst1)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
  all_goals
    try (cases hl : isWarpLeader t <;> simp [hl] at hst0 <;> subst hst0)
    try (cases hl : isWarpLeader t <;> simp [hl] at hst1 <;> subst hst1)
    simp only [startEvent, memLoadEvent, memStoreEvent, shflBflyEvent, shflIdxEvent,
      barArriveEvent, barReturnEvent, exitEvent] at hk
    cases hk
  · have hp0 : p = ⟨thread t, if isWarpLeader t then 49 else 44, 0, 0⟩ := by
      simpa [barArriveEvent] using ho.symm
    subst p
    exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, counterBarrierGen_bar0_eq (p := 0) he, he⟩⟩
  · have hp1 : p = ⟨thread t, if isWarpLeader t then 92 else 82, 0, 0⟩ := by
      simpa [barArriveEvent] using ho.symm
    subst p
    exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, counterBarrierGen_bar1_eq (p := 0) he, he⟩⟩

private theorem buggy_barrierReturn_cases (id : Nat) (p : ProgramPoint) (use : BarrierUse)
    (h : buggyGraph.barrierReturn? id = some (p, use)) :
    ∃ t : Tid, p.thread = thread t ∧ use = ⟨1, some 64, true⟩ ∧ p.slot = 1 ∧ p.phase = 1 ∧
      ((p.instruction = (if isWarpLeader t then 49 else 44) ∧
          counterBarrierGen buggyBaseGraph id = 0 ∧
          buggyGraph.event? id = some (barReturnEvent t (if isWarpLeader t then 49 else 44))) ∨
       (p.instruction = (if isWarpLeader t then 92 else 82) ∧
          counterBarrierGen buggyBaseGraph id = 1 ∧
          buggyGraph.event? id = some (barReturnEvent t (if isWarpLeader t then 92 else 82)))) := by
  obtain ⟨ev, he, ho, hk⟩ := ExecutionGraph.return_info buggyGraph id p use h
  have hf := buggy_all_events_form id ev he
  simp only [BuggyEventForm, ho] at hf
  rcases hf.2.2.2 with ⟨t, hthread, hmem, _⟩
  refine ⟨t, hthread, ?_⟩
  simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
    buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hst0) |
    (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hst1)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
  all_goals
    try (cases hl : isWarpLeader t <;> simp [hl] at hst0 <;> subst hst0)
    try (cases hl : isWarpLeader t <;> simp [hl] at hst1 <;> subst hst1)
    simp only [startEvent, memLoadEvent, memStoreEvent, shflBflyEvent, shflIdxEvent,
      barArriveEvent, barReturnEvent, exitEvent] at hk
    cases hk
  · have hp0 : p = ⟨thread t, if isWarpLeader t then 49 else 44, 1, 1⟩ := by
      simpa [barReturnEvent] using ho.symm
    subst p
    exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, counterBarrierGen_bar0_eq (p := 1) he, he⟩⟩
  · have hp1 : p = ⟨thread t, if isWarpLeader t then 92 else 82, 1, 1⟩ := by
      simpa [barReturnEvent] using ho.symm
    subst p
    exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, counterBarrierGen_bar1_eq (p := 1) he, he⟩⟩

private theorem arrival_programPoint {g : ExecutionGraph SymbolicByte} {id : Nat}
    {p : ProgramPoint} {use : BarrierUse} (h : g.barrierArrival? id = some (p, use)) :
    g.programPoint id = some p := by
  obtain ⟨ev, he, ho, _⟩ := ExecutionGraph.arrival_info g id p use h
  simp [ExecutionGraph.programPoint, he, Event.programPoint, ho, EventOrigin.programPoint]

private theorem return_programPoint {g : ExecutionGraph SymbolicByte} {id : Nat}
    {p : ProgramPoint} {use : BarrierUse} (h : g.barrierReturn? id = some (p, use)) :
    g.programPoint id = some p := by
  obtain ⟨ev, he, ho, _⟩ := ExecutionGraph.return_info g id p use h
  simp [ExecutionGraph.programPoint, he, Event.programPoint, ho, EventOrigin.programPoint]

private theorem shuffle_programPoint {g : ExecutionGraph SymbolicByte} {id : Nat}
    {p : ProgramPoint} {r : ShuffleRecord} (h : g.shuffle? id = some (p, r)) :
    g.programPoint id = some p := by
  simp only [ExecutionGraph.shuffle?] at h
  cases he : g.event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [Event.shuffle?, ExecutionGraph.programPoint,
      Event.programPoint, EventOrigin.programPoint]

private theorem buggy_barArrive_mem_zero (t : Tid) :
    barArriveEvent t (if isWarpLeader t then 49 else 44) ∈ buggyThreadEvents t := by
  simp [buggyThreadEvents, buggyPostBar0ToBar1Events]

private theorem buggy_barArrive_mem_one (t : Tid) :
    barArriveEvent t (if isWarpLeader t then 92 else 82) ∈ buggyThreadEvents t := by
  simp [buggyThreadEvents, buggyPostBar1Events]

theorem buggy_barrier_protocol :
    buggyGraph.FullCTABarrierRules geometry buggyWitness.barriers := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a p use ha
    rcases buggy_barrierArrival_cases a p use ha with ⟨t, _, rfl, _⟩
    decide
  · intro ret p use hr
    rcases buggy_barrierReturn_cases ret p use hr with ⟨t, ht, hu, hs, hph, ⟨hi, hgen, hrev⟩ | ⟨hi, hgen, hrev⟩⟩
    · have ⟨a, haev⟩ := buggy_event_of_thread_mem t _ (buggy_barArrive_mem_zero t)
      have ha : buggyGraph.barrierArrival? a = some (⟨thread t, if isWarpLeader t then 49 else 44, 0, 0⟩, ⟨1, some 64, true⟩) := by
        simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
      have hga := counterBarrierGen_bar0_eq (p := 0) haev
      refine ⟨a, ⟨_, _, ha, ht.symm, by rw [hu], ?_⟩, ?_⟩
      · change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
        rw [hga, hgen]
      · refine ⟨⟨thread t, if isWarpLeader t then 49 else 44, 0, 0⟩, p, ?_, ?_, ht.symm, Or.inr ⟨hi.symm, by dsimp; rw [hph]; decide⟩⟩
        · simp [ExecutionGraph.programPoint, haev, barArriveEvent, Event.programPoint, EventOrigin.programPoint]
        · simp only [ExecutionGraph.programPoint, hrev, Option.bind_some, barReturnEvent,
            Event.programPoint, EventOrigin.programPoint, Option.some.injEq]
          cases p; simp_all
    · have ⟨a, haev⟩ := buggy_event_of_thread_mem t _ (buggy_barArrive_mem_one t)
      have ha : buggyGraph.barrierArrival? a = some (⟨thread t, if isWarpLeader t then 92 else 82, 0, 0⟩, ⟨1, some 64, true⟩) := by
        simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
      have hga := counterBarrierGen_bar1_eq (p := 0) haev
      refine ⟨a, ⟨_, _, ha, ht.symm, by rw [hu], ?_⟩, ?_⟩
      · change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
        rw [hga, hgen]
      · refine ⟨⟨thread t, if isWarpLeader t then 92 else 82, 0, 0⟩, p, ?_, ?_, ht.symm, Or.inr ⟨hi.symm, by dsimp; rw [hph]; decide⟩⟩
        · simp [ExecutionGraph.programPoint, haev, barArriveEvent, Event.programPoint, EventOrigin.programPoint]
        · simp only [ExecutionGraph.programPoint, hrev, Option.bind_some, barReturnEvent,
            Event.programPoint, EventOrigin.programPoint, Option.some.injEq]
          cases p; simp_all
  · intro a b p q ua ub ha hb hth _ hgen
    rcases buggy_barrierArrival_cases a p ua ha with ⟨ta, hta, hua, hsa, hpa, ⟨hia, hga, hea⟩ | ⟨hia, hga, hea⟩⟩ <;>
    rcases buggy_barrierArrival_cases b q ub hb with ⟨tb, htb, hub, hsb, hpb, ⟨hib, hgb, heb⟩ | ⟨hib, hgb, heb⟩⟩
    · have ht : ta = tb := thread_injective (hta.symm.trans (hth.trans htb))
      subst tb
      have hpq : p = q := by
        cases p; cases q
        have h1 := hta.trans htb.symm
        have h2 := hia.trans hib.symm
        have h3 := hsa.trans hsb.symm
        have h4 := hpa.trans hpb.symm
        simp_all
      subst q
      have hp_eq : p = ⟨thread ta, if isWarpLeader ta then 49 else 44, 0, 0⟩ := by
        cases p; simp_all
      exact buggy_programPoints a b p
        (by rw [hp_eq]; simp [ExecutionGraph.programPoint, hea, barArriveEvent, Event.programPoint, EventOrigin.programPoint])
        (by rw [hp_eq]; simp [ExecutionGraph.programPoint, heb, barArriveEvent, Event.programPoint, EventOrigin.programPoint])
    · change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph b at hgen
      rw [hga, hgb] at hgen; cases hgen
    · change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph b at hgen
      rw [hga, hgb] at hgen; cases hgen
    · have ht : ta = tb := thread_injective (hta.symm.trans (hth.trans htb))
      subst tb
      have hpq : p = q := by
        cases p; cases q
        have h1 := hta.trans htb.symm
        have h2 := hia.trans hib.symm
        have h3 := hsa.trans hsb.symm
        have h4 := hpa.trans hpb.symm
        simp_all
      subst q
      have hp_eq : p = ⟨thread ta, if isWarpLeader ta then 92 else 82, 0, 0⟩ := by
        cases p; simp_all
      exact buggy_programPoints a b p
        (by rw [hp_eq]; simp [ExecutionGraph.programPoint, hea, barArriveEvent, Event.programPoint, EventOrigin.programPoint])
        (by rw [hp_eq]; simp [ExecutionGraph.programPoint, heb, barArriveEvent, Event.programPoint, EventOrigin.programPoint])
  · intro a b p q ua ub ha hb hth _ hpo
    rcases buggy_barrierArrival_cases a p ua ha with ⟨ta, hta, _, _, hpa, ⟨hia, hga, _⟩ | ⟨hia, hga, _⟩⟩ <;>
    rcases buggy_barrierArrival_cases b q ub hb with ⟨tb, htb, _, _, hpb, ⟨hib, hgb, _⟩ | ⟨hib, hgb, _⟩⟩
    · have ht : ta = tb := thread_injective (hta.symm.trans (hth.trans htb))
      subst tb
      have hpa' := arrival_programPoint ha
      have hpb' := arrival_programPoint hb
      obtain ⟨pa, pb, hpa2, hpb2, hbefore⟩ := hpo
      have hp1 : pa = p := Option.some.inj (hpa2.symm.trans hpa')
      have hp2 : pb = q := Option.some.inj (hpb2.symm.trans hpb')
      subst hp1; subst hp2
      rcases hbefore with ⟨_, hlt | ⟨heq, hph⟩⟩ <;> simp_all <;> omega
    · change counterBarrierGen buggyBaseGraph a = 0 at hga
      change counterBarrierGen buggyBaseGraph b = 1 at hgb
      change counterBarrierGen buggyBaseGraph a < counterBarrierGen buggyBaseGraph b
      omega
    · have ht : ta = tb := thread_injective (hta.symm.trans (hth.trans htb))
      subst tb
      have hpa' := arrival_programPoint ha
      have hpb' := arrival_programPoint hb
      obtain ⟨pa, pb, hpa2, hpb2, hbefore⟩ := hpo
      have hp1 : pa = p := Option.some.inj (hpa2.symm.trans hpa')
      have hp2 : pb = q := Option.some.inj (hpb2.symm.trans hpb')
      subst hp1; subst hp2
      have h92 : (if isWarpLeader ta then 92 else 82) > (if isWarpLeader ta then 49 else 44) := by
        split_ifs <;> omega
      rcases hbefore with ⟨_, hlt | ⟨heq, hph⟩⟩ <;> simp_all <;> omega
    · have ht : ta = tb := thread_injective (hta.symm.trans (hth.trans htb))
      subst tb
      have hpa' := arrival_programPoint ha
      have hpb' := arrival_programPoint hb
      obtain ⟨pa, pb, hpa2, hpb2, hbefore⟩ := hpo
      have hp1 : pa = p := Option.some.inj (hpa2.symm.trans hpa')
      have hp2 : pb = q := Option.some.inj (hpb2.symm.trans hpb')
      subst hp1; subst hp2
      rcases hbefore with ⟨_, hlt | ⟨heq, hph⟩⟩ <;> simp_all <;> omega
  · intro ret p use hr hnone
    rcases buggy_barrierReturn_cases ret p use hr with ⟨_, _, rfl, _⟩
    cases hnone
  · intro ret p use n hr hcount
    rcases buggy_barrierReturn_cases ret p use hr with ⟨t, ht, rfl, _, _, ⟨hi, hgen, _⟩ | ⟨hi, hgen, _⟩⟩
    · injection hcount with hn
      subst n
      refine ⟨geometry.threads, geometry.threads_nodup, by decide, ?_, ?_, ?_⟩
      · intro th hth
        obtain ⟨u, rfl⟩ := (mem_geometry_threads_iff th).mp hth
        refine ⟨hth, by rw [ht, thread_cta u, thread_cta t], Or.inl ?_⟩
        have ⟨a, haev⟩ := buggy_event_of_thread_mem u _ (buggy_barArrive_mem_zero u)
        have ha : buggyGraph.barrierArrival? a = some (⟨thread u, if isWarpLeader u then 49 else 44, 0, 0⟩, ⟨1, some 64, true⟩) := by
          simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
        have hga := counterBarrierGen_bar0_eq (p := 0) haev
        exact ⟨a, _, _, ha, rfl, rfl, by
          change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
          rw [hga, hgen]⟩
      · intro a point actual ha _ hres hga
        rcases buggy_barrierArrival_cases a point actual ha with ⟨u, hu, rfl, _, _, _⟩
        exact ⟨by decide, by rw [hu]; exact thread_mem_geometry u⟩
      · intro th hth _ _
        obtain ⟨u, rfl⟩ := (mem_geometry_threads_iff th).mp hth
        have ⟨a, haev⟩ := buggy_event_of_thread_mem u _ (buggy_barArrive_mem_zero u)
        have ha : buggyGraph.barrierArrival? a = some (⟨thread u, if isWarpLeader u then 49 else 44, 0, 0⟩, ⟨1, some 64, true⟩) := by
          simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
        have hga := counterBarrierGen_bar0_eq (p := 0) haev
        exact Or.inl ⟨a, _, _, ha, rfl, rfl, by
          change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
          rw [hga, hgen]⟩
    · injection hcount with hn
      subst n
      refine ⟨geometry.threads, geometry.threads_nodup, by decide, ?_, ?_, ?_⟩
      · intro th hth
        obtain ⟨u, rfl⟩ := (mem_geometry_threads_iff th).mp hth
        refine ⟨hth, by rw [ht, thread_cta u, thread_cta t], Or.inl ?_⟩
        have ⟨a, haev⟩ := buggy_event_of_thread_mem u _ (buggy_barArrive_mem_one u)
        have ha : buggyGraph.barrierArrival? a = some (⟨thread u, if isWarpLeader u then 92 else 82, 0, 0⟩, ⟨1, some 64, true⟩) := by
          simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
        have hga := counterBarrierGen_bar1_eq (p := 0) haev
        exact ⟨a, _, _, ha, rfl, rfl, by
          change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
          rw [hga, hgen]⟩
      · intro a point actual ha _ hres hga
        rcases buggy_barrierArrival_cases a point actual ha with ⟨u, hu, rfl, _, _, _⟩
        exact ⟨by decide, by rw [hu]; exact thread_mem_geometry u⟩
      · intro th hth _ _
        obtain ⟨u, rfl⟩ := (mem_geometry_threads_iff th).mp hth
        have ⟨a, haev⟩ := buggy_event_of_thread_mem u _ (buggy_barArrive_mem_one u)
        have ha : buggyGraph.barrierArrival? a = some (⟨thread u, if isWarpLeader u then 92 else 82, 0, 0⟩, ⟨1, some 64, true⟩) := by
          simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
        have hga := counterBarrierGen_bar1_eq (p := 0) haev
        exact Or.inl ⟨a, _, _, ha, rfl, rfl, by
          change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
          rw [hga, hgen]⟩
  · intro ret p use hr
    rcases buggy_barrierReturn_cases ret p use hr with ⟨t, ht, rfl, hs, hph, ⟨hi, hgen, _⟩ | ⟨hi, hgen, _⟩⟩
    · have ⟨a, haev⟩ := buggy_event_of_thread_mem t _ (buggy_barArrive_mem_zero t)
      have ha : buggyGraph.barrierArrival? a = some (⟨thread t, if isWarpLeader t then 49 else 44, 0, 0⟩, ⟨1, some 64, true⟩) := by
        simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
      have hga := counterBarrierGen_bar0_eq (p := 0) haev
      refine ⟨hs, hph, a, ?_, ?_⟩
      · simp only [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?,
          Option.bind_some, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by cases p; simp_all, trivial⟩
      · change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
        rw [hga, hgen]
    · have ⟨a, haev⟩ := buggy_event_of_thread_mem t _ (buggy_barArrive_mem_one t)
      have ha : buggyGraph.barrierArrival? a = some (⟨thread t, if isWarpLeader t then 92 else 82, 0, 0⟩, ⟨1, some 64, true⟩) := by
        simp [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?]
      have hga := counterBarrierGen_bar1_eq (p := 0) haev
      refine ⟨hs, hph, a, ?_, ?_⟩
      · simp only [ExecutionGraph.barrierArrival?, haev, barArriveEvent, Event.barrierArrival?,
          Option.bind_some, Option.some.injEq, Prod.mk.injEq]
        exact ⟨by cases p; simp_all, trivial⟩
      · change counterBarrierGen buggyBaseGraph a = counterBarrierGen buggyBaseGraph ret
        rw [hga, hgen]

noncomputable def buggyShuffleInst (t : Tid) (k : Fin 12) : Nat :=
  let s1 := if isWarpLeader t then 0 else 5
  let b0 := if isWarpLeader t then 49 else 44
  let b1 := if isWarpLeader t then 92 else 82
  match k with
  | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 20 | ⟨2, _⟩ => 25 | ⟨3, _⟩ => 30 | ⟨4, _⟩ => 35
  | ⟨5, _⟩ => b0 + 6
  | ⟨6, _⟩ => 66 - s1 | ⟨7, _⟩ => 70 - s1 | ⟨8, _⟩ => 74 - s1 | ⟨9, _⟩ => 78 - s1 | ⟨10, _⟩ => 82 - s1
  | ⟨11, _⟩ => b1 + 8

noncomputable def buggyShuffleRec (t : Tid) (k : Fin 12) : ShuffleRecord :=
  let r0Val : ℝ := if t.val < 32 then 32 else 0
  let idxIn : ℝ := if isWarpLeader t then r0Val else 0
  let idxIn1 : ℝ := if isWarpLeader t then 64 else 32
  match k with
  | ⟨0, _⟩ => ⟨.butterfly, ⟨16, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 0, .real .f32 0⟩
  | ⟨1, _⟩ => ⟨.butterfly, ⟨8, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 0, .real .f32 0⟩
  | ⟨2, _⟩ => ⟨.butterfly, ⟨4, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 0, .real .f32 0⟩
  | ⟨3, _⟩ => ⟨.butterfly, ⟨2, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 0, .real .f32 0⟩
  | ⟨4, _⟩ => ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 0, .real .f32 0⟩
  | ⟨5, _⟩ => ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 idxIn, .real .f32 r0Val⟩
  | ⟨6, _⟩ => ⟨.butterfly, ⟨16, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 1, .real .f32 1⟩
  | ⟨7, _⟩ => ⟨.butterfly, ⟨8, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 2, .real .f32 2⟩
  | ⟨8, _⟩ => ⟨.butterfly, ⟨4, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 4, .real .f32 4⟩
  | ⟨9, _⟩ => ⟨.butterfly, ⟨2, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 8, .real .f32 8⟩
  | ⟨10, _⟩ => ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 16, .real .f32 16⟩
  | ⟨11, _⟩ => ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 idxIn1, .real .f32 64⟩

private theorem buggy_shuffle_mem (t : Tid) (k : Fin 12) :
    ⟨.program ⟨thread t, buggyShuffleInst t k, 0, 0⟩, .shuffle (buggyShuffleRec t k)⟩ ∈ buggyThreadEvents t := by
  fin_cases k <;> by_cases hl : isWarpLeader t = true <;>
    simp [hl, buggyShuffleInst, buggyShuffleRec, buggyThreadEvents, buggyPreBar0Events,
      buggyPostBar0ToBar1Events, buggyPostBar1Events, buggyRound0BflyEvents,
      shflBflyEvent, shflIdxEvent]

private theorem buggy_shuffle_gen_eq (id : Nat) (t : Tid) (k : Fin 12)
    (he : buggyGraph.event? id = some ⟨.program ⟨thread t, buggyShuffleInst t k, 0, 0⟩, .shuffle (buggyShuffleRec t k)⟩) :
    counterShuffleGen buggyBaseGraph id = k.val := by
  simp only [counterShuffleGen, show buggyBaseGraph.event? id = some _ from he, tidOfThreadId_thread]
  fin_cases k <;> by_cases hl : isWarpLeader t = true
  all_goals
    try (have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl)
    try (have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl)
    simp [hl, hm, buggyShuffleInst]
    try split_ifs <;> try omega

private theorem buggy_shuffle_cases (id : Nat) (p : ProgramPoint) (r : ShuffleRecord)
    (h : buggyGraph.shuffle? id = some (p, r)) :
    ∃ (t : Tid) (k : Fin 12),
      p = ⟨thread t, buggyShuffleInst t k, 0, 0⟩ ∧
      r = buggyShuffleRec t k ∧
      counterShuffleGen buggyBaseGraph id = k.val := by
  simp only [ExecutionGraph.shuffle?] at h
  cases he : buggyGraph.event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    have hf := buggy_all_events_form id ev he
    cases orig : ev.origin with
    | program pt =>
      simp only [BuggyEventForm, orig] at hf
      rcases hf.2.2.2 with ⟨t, hthread, hmem, _⟩
      simp only [Event.shuffle?, orig] at h
      cases hk : ev.kind with
      | shuffle rec =>
        simp only [hk] at h
        have hpr := Option.some.inj h
        injection hpr with hp hr
        have hev : ev = ⟨.program pt, .shuffle rec⟩ := by cases ev; simp_all
        rw [hev] at hmem he
        simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
          buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with (((((h0 | h0 | h0 | h0 | h0 | h0) | (h0 | h0 | h0 | h0 | h0)) | hst0) |
          (((h0 | h0 | h0 | h0 | h0 | h0) | (h0 | h0 | h0 | h0 | h0 | h0)) | hst1)) |
          (h0 | h0 | h0 | h0 | h0 | h0 | h0))
        all_goals
          try (cases hl : isWarpLeader t <;> simp [hl, memStoreEvent] at hst0 <;> cases hst0)
          try (cases hl : isWarpLeader t <;> simp [hl, memStoreEvent] at hst1 <;> cases hst1)
          first
          | (simp only [startEvent, memLoadEvent, memStoreEvent, barArriveEvent, barReturnEvent, exitEvent, Event.mk.injEq] at h0; cases h0.2; done)
          | skip
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨0, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨0, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨1, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨1, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨2, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨2, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨3, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨3, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨4, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨4, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflIdxEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨5, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨5, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨6, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨6, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨7, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨7, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨8, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨8, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨9, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨9, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflBflyEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨10, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨10, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
        · simp only [shflIdxEvent, Event.mk.injEq, EventOrigin.program.injEq, EventKind.shuffle.injEq] at h0
          rcases h0 with ⟨hp', hr'⟩
          refine ⟨t, ⟨11, by decide⟩, ?_, ?_, ?_⟩
          · rw [← hp, hp']; simp [buggyShuffleInst]
          · rw [← hr, hr']; simp [buggyShuffleRec]
          · refine buggy_shuffle_gen_eq id t ⟨11, by decide⟩ ?_
            rw [hp', hr'] at he; exact he
      | _ => simp [hk] at h
    | _ => simp [Event.shuffle?, orig] at h

private theorem members_all_includes (lane : Fin 32) :
    (BitVec.ofInt 32 (-1)).getLsbD lane.val = true := by
  fin_cases lane <;> decide

private theorem buggyShuffleInst_mono (t : Tid) (k1 k2 : Fin 12) :
    buggyShuffleInst t k1 < buggyShuffleInst t k2 → k1.val < k2.val := by
  fin_cases k1 <;> fin_cases k2 <;> by_cases hl : isWarpLeader t = true <;>
    (try simp [hl, buggyShuffleInst]) <;> try omega

theorem buggy_shuffle_protocol :
    buggyGraph.ShuffleRules geometry buggyWitness.shuffles := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id point record h
    rcases buggy_shuffle_cases id point record h with ⟨t, k, _, rfl, _⟩
    change (buggyShuffleRec t k).control.members.getLsbD point.thread.lane.val = true
    have hm : (buggyShuffleRec t k).control.members = BitVec.ofInt 32 (-1) := by fin_cases k <;> rfl
    rw [hm]
    exact members_all_includes point.thread.lane
  · intro a b p q ra rb ha hb hth hgen
    rcases buggy_shuffle_cases a p ra ha with ⟨ta, ka, rfl, rfl, hga⟩
    rcases buggy_shuffle_cases b q rb hb with ⟨tb, kb, rfl, rfl, hgb⟩
    have ht : ta = tb := thread_injective hth
    subst tb
    change counterShuffleGen buggyBaseGraph a = counterShuffleGen buggyBaseGraph b at hgen
    have hk : ka = kb := Fin.ext (by omega)
    subst kb
    exact buggy_programPoints a b ⟨thread ta, buggyShuffleInst ta ka, 0, 0⟩
      (shuffle_programPoint ha) (shuffle_programPoint hb)
  · intro a b p q ra rb ha hb hpo
    rcases buggy_shuffle_cases a p ra ha with ⟨ta, ka, rfl, rfl, hga⟩
    rcases buggy_shuffle_cases b q rb hb with ⟨tb, kb, rfl, rfl, hgb⟩
    obtain ⟨pa, pb, hpa, hpb, hbefore⟩ := hpo
    have hpa' := Option.some.inj (hpa.symm.trans (shuffle_programPoint ha))
    have hpb' := Option.some.inj (hpb.symm.trans (shuffle_programPoint hb))
    subst hpa'; subst hpb'
    have ht : ta = tb := thread_injective hbefore.1
    subst tb
    have hlt : buggyShuffleInst ta ka < buggyShuffleInst ta kb := by
      rcases hbefore.2 with h | ⟨_, h⟩
      · exact h
      · exact False.elim (Nat.not_lt_zero _ h)
    change counterShuffleGen buggyBaseGraph a < counterShuffleGen buggyBaseGraph b
    rw [hga, hgb]
    exact buggyShuffleInst_mono ta ka kb hlt
  · intro a b p q ra rb ha hb _ hgen
    rcases buggy_shuffle_cases a p ra ha with ⟨ta, ka, rfl, rfl, hga⟩
    rcases buggy_shuffle_cases b q rb hb with ⟨tb, kb, rfl, rfl, hgb⟩
    change counterShuffleGen buggyBaseGraph a = counterShuffleGen buggyBaseGraph b at hgen
    have hk : ka = kb := Fin.ext (by omega)
    subst kb
    fin_cases ka <;> exact ⟨rfl, rfl⟩
  · intro id point record h th hth hsame _
    rcases buggy_shuffle_cases id point record h with ⟨t, k, rfl, rfl, hgen⟩
    obtain ⟨u, rfl⟩ := (mem_geometry_threads_iff th).mp hth
    have ⟨other, hoev⟩ := buggy_event_of_thread_mem u _ (buggy_shuffle_mem u k)
    have hother : buggyGraph.shuffle? other =
        some (⟨thread u, buggyShuffleInst u k, 0, 0⟩, buggyShuffleRec u k) := by
      simp [ExecutionGraph.shuffle?, hoev, Event.shuffle?]
    have hgo := buggy_shuffle_gen_eq other u k hoev
    refine Or.inl ⟨other, ⟨thread u, buggyShuffleInst u k, 0, 0⟩, buggyShuffleRec u k, hother, rfl, ?_⟩
    change counterShuffleGen buggyBaseGraph other = counterShuffleGen buggyBaseGraph id
    rw [hgo, hgen]
  · intro a b p q ra rb ha hb hsame hgen hpartner _
    rcases buggy_shuffle_cases a p ra ha with ⟨ta, ka, rfl, rfl, hga⟩
    rcases buggy_shuffle_cases b q rb hb with ⟨tb, kb, rfl, rfl, hgb⟩
    change counterShuffleGen buggyBaseGraph a = counterShuffleGen buggyBaseGraph b at hgen
    have hk : ka = kb := Fin.ext (by omega)
    subst kb
    have hwarp : ta.val / 32 = tb.val / 32 := by
      have h := hsame.2
      rw [thread_warp ta, thread_warp tb] at h
      exact h
    fin_cases ka
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · have hidx : shufflePartner .index (thread ta).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩ =
          (⟨0, by decide⟩, true) := shuffle_index_broadcast_zero (thread ta).lane
      dsimp only [buggyShuffleRec] at hpartner ⊢
      have hpl := congrArg Fin.val hpartner
      rw [hidx, thread_lane] at hpl
      have hleader : isWarpLeader tb = true := by simp [isWarpLeader, hpl]
      have halt : ta.val < 32 ↔ tb.val < 32 := by omega
      simp [hleader, halt]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · have hidx : shufflePartner .index (thread ta).lane ⟨0, 31, BitVec.ofInt 32 (-1)⟩ =
          (⟨0, by decide⟩, true) := shuffle_index_broadcast_zero (thread ta).lane
      dsimp only [buggyShuffleRec] at hpartner ⊢
      have hpl := congrArg Fin.val hpartner
      rw [hidx, thread_lane] at hpl
      have hleader : isWarpLeader tb = true := by simp [isWarpLeader, hpl]
      simp [hleader]

-- ============================================================================
-- 6. Strict rank monotonicity across po, barrierSW, completionSW, base, rf, co, fr, cause
-- ============================================================================

private theorem evRank_program_mono (t : Tid) (e1 e2 : Event SymbolicByte)
    (p1 p2 : ProgramPoint)
    (ho1 : e1.origin = .program p1) (ho2 : e2.origin = .program p2)
    (ht1 : p1.thread = thread t) (ht2 : p2.thread = thread t)
    (hp1 : p1.phase ≤ 1) (hp2 : p2.phase ≤ 1)
    (hret2 : p2.phase = 1 → p2.instruction = (if isWarpLeader t then 49 else 44) ∨
      p2.instruction = (if isWarpLeader t then 92 else 82))
    (hbefore : p1.before p2) :
    evRank e1 < evRank e2 := by
  have h1' : tidOfThreadId p1.thread = t.val := by rw [ht1, tidOfThreadId_thread]
  have h2' : tidOfThreadId p2.thread = t.val := by rw [ht2, tidOfThreadId_thread]
  have hl : (t.val % 32 = 0) ↔ isWarpLeader t = true := by simp [isWarpLeader]
  unfold evRank
  rw [ho1, ho2]
  dsimp only
  rw [h1', h2']
  rcases hbefore.2 with hlt | ⟨heq, hplt⟩ <;> by_cases hlt' : isWarpLeader t = true
  · have hmod : t.val % 32 = 0 := hl.mpr hlt'
    rcases (by omega : p2.phase = 0 ∨ p2.phase = 1) with h2z | h2o
    · simp only [hmod, ↓reduceIte, h2z]; split_ifs <;> omega
    · rcases hret2 h2o with h2a | h2b
      · simp only [hlt', ite_true] at h2a
        simp only [hmod, ↓reduceIte, h2o]; split_ifs <;> omega
      · simp only [hlt', ite_true] at h2b
        simp only [hmod, ↓reduceIte, h2o]; split_ifs <;> omega
  · have hnl : isWarpLeader t = false := Bool.eq_false_iff.mpr hlt'
    have hmod : t.val % 32 ≠ 0 := by intro hm; exact hlt' (hl.mp hm)
    rcases (by omega : p2.phase = 0 ∨ p2.phase = 1) with h2z | h2o
    · simp only [hmod, ↓reduceIte, h2z]; split_ifs <;> omega
    · rcases hret2 h2o with h2a | h2b
      · simp only [hnl, ite_false, Bool.false_eq_true] at h2a
        simp only [hmod, ↓reduceIte, h2o]; split_ifs <;> omega
      · simp only [hnl, ite_false, Bool.false_eq_true] at h2b
        simp only [hmod, ↓reduceIte, h2o]; split_ifs <;> omega
  · have hmod : (t.val % 32 = 0) = True := eq_true (hl.mpr hlt')
    have h1z : p1.phase = 0 := by omega
    have h2o : p2.phase = 1 := by omega
    rw [heq, h1z, h2o]
    rcases hret2 h2o with h2a | h2b
    · simp only [hlt', ite_true] at h2a
      simp [hmod, h2a]
    · simp only [hlt', ite_true] at h2b
      simp [hmod, h2b]
  · have hnl : isWarpLeader t = false := Bool.eq_false_iff.mpr hlt'
    have hmod : (t.val % 32 = 0) = False := eq_false (fun hm => hlt' (hl.mp hm))
    have h1z : p1.phase = 0 := by omega
    have h2o : p2.phase = 1 := by omega
    rw [heq, h1z, h2o]
    rcases hret2 h2o with h2a | h2b
    · simp only [hnl, ite_false, Bool.false_eq_true] at h2a
      simp [hmod, h2a]
    · simp only [hnl, ite_false, Bool.false_eq_true] at h2b
      simp [hmod, h2b]

theorem idRank_po_lt {x y : Nat} (h : buggyGraph.po x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  obtain ⟨px, py, hpx, hpy, hbefore⟩ := h
  simp only [ExecutionGraph.programPoint] at hpx hpy
  cases hx : buggyGraph.event? x with
  | none => simp [hx] at hpx
  | some ex =>
    cases hy : buggyGraph.event? y with
    | none => simp [hy] at hpy
    | some ey =>
      simp only [hx, hy, Option.bind_some, Event.programPoint] at hpx hpy
      cases hox : ex.origin with
      | program px' =>
        cases hoy : ey.origin with
        | program py' =>
          simp only [hox, hoy, EventOrigin.programPoint, Option.some.injEq] at hpx hpy
          subst px'; subst py'
          have hfx := buggy_all_events_form x ex hx
          have hfy := buggy_all_events_form y ey hy
          dsimp only [BuggyEventForm] at hfx hfy
          rw [hox] at hfx; rw [hoy] at hfy
          rcases hfx.2.2.2 with ⟨tx, htx, _, _, hp1, _⟩
          rcases hfy.2.2.2 with ⟨ty, hty, _, _, hp2, hret2⟩
          have ht : tx = ty := thread_injective (htx.symm.trans (hbefore.1.trans hty))
          subst ty
          simp only [idRank, show buggyBaseGraph.event? x = some ex from hx,
            show buggyBaseGraph.event? y = some ey from hy]
          exact evRank_program_mono tx ex ey px py hox hoy htx hty hp1 hp2 hret2 hbefore
        | _ => simp [hoy, EventOrigin.programPoint] at hpy
      | _ => simp [hox, EventOrigin.programPoint] at hpx

theorem idRank_barrierSW_lt {x y : Nat}
    (h : buggyGraph.barrierSW buggyWitness.barriers x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  obtain ⟨a, b, pa, pb, ua, ub, ha, hb, hoa, hob, hka, hkb, hcta, hres, hgen⟩ := h
  have hba : buggyGraph.barrierArrival? x = some (pa, ua) := by
    simp [ExecutionGraph.barrierArrival?, ha, hoa, hka, Event.barrierArrival?]
  have hbr : buggyGraph.barrierReturn? y = some (pb, ub) := by
    simp [ExecutionGraph.barrierReturn?, hb, hob, hkb, Event.barrierReturn?]
  rcases buggy_barrierArrival_cases x pa ua hba with ⟨ta, hta, _, _, hpa, ⟨hia, hga, hea⟩ | ⟨hia, hga, hea⟩⟩ <;>
  rcases buggy_barrierReturn_cases y pb ub hbr with ⟨tb, htb, _, _, hpb, ⟨hib, hgb, heb⟩ | ⟨hib, hgb, heb⟩⟩
  · have hrx : idRank buggyBaseGraph x = 200 := by
      simp only [idRank, show buggyBaseGraph.event? x = some _ from hea, evRank, barArriveEvent, tidOfThreadId_thread]
      by_cases hl : ta.val % 32 = 0 <;> simp [hl, isWarpLeader]
    have hry : idRank buggyBaseGraph y = 300 := by
      simp only [idRank, show buggyBaseGraph.event? y = some _ from heb, evRank, barReturnEvent, tidOfThreadId_thread]
      by_cases hl : tb.val % 32 = 0 <;> simp [hl, isWarpLeader]
    omega
  · change counterBarrierGen buggyBaseGraph x = counterBarrierGen buggyBaseGraph y at hgen
    rw [hga, hgb] at hgen; cases hgen
  · change counterBarrierGen buggyBaseGraph x = counterBarrierGen buggyBaseGraph y at hgen
    rw [hga, hgb] at hgen; cases hgen
  · have hrx : idRank buggyBaseGraph x = 800 := by
      simp only [idRank, show buggyBaseGraph.event? x = some _ from hea, evRank, barArriveEvent, tidOfThreadId_thread]
      by_cases hl : ta.val % 32 = 0 <;> simp [hl, isWarpLeader]
    have hry : idRank buggyBaseGraph y = 900 := by
      simp only [idRank, show buggyBaseGraph.event? y = some _ from heb, evRank, barReturnEvent, tidOfThreadId_thread]
      by_cases hl : tb.val % 32 = 0 <;> simp [hl, isWarpLeader]
    omega

theorem idRank_completionSW_lt {x y : Nat} (h : buggyGraph.completionSW x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  rcases h with ⟨a, b, p, launch, ha, hb, hoa, hka, hob, hkb, _⟩ |
      ⟨a, b, launch, addr, ha, hb, hoa, hka, hob, hkb⟩ |
      ⟨a, b, p, launch, ha, hb, hoa, hka, hob, hkb, _⟩ |
      ⟨a, b, th, inst, ag, sl, launch, ha, hb, hoa, hob, _, _⟩
  · have hfa := buggy_all_events_form x a ha
    unfold BuggyEventForm at hfa
    rw [hoa] at hfa
    rcases hfa.2.2.2 with ⟨t, _, _, hle, _⟩
    have hrx : idRank buggyBaseGraph x < 2000 := by
      simp only [idRank, show buggyBaseGraph.event? x = some a from ha, evRank, hoa]
      split_ifs <;> omega
    have hry : idRank buggyBaseGraph y = 2000 := by
      simp [idRank, show buggyBaseGraph.event? y = some b from hb, evRank, hob, hkb]
    omega
  · have hrx : idRank buggyBaseGraph x = 2000 := by
      simp [idRank, show buggyBaseGraph.event? x = some a from ha, evRank, hoa, hka]
    have hry : idRank buggyBaseGraph y = 2100 := by
      simp [idRank, show buggyBaseGraph.event? y = some b from hb, evRank, hob]
    omega
  · have hrx : idRank buggyBaseGraph x = 0 := by
      simp [idRank, show buggyBaseGraph.event? x = some a from ha, evRank, hoa, hka]
    have hfb := buggy_all_events_form y b hb
    unfold BuggyEventForm at hfb
    rw [hob] at hfb
    rcases hfb.2.2.2 with ⟨t, _, _, _⟩
    have hry : 100 ≤ idRank buggyBaseGraph y := by
      simp only [idRank, show buggyBaseGraph.event? y = some b from hb, evRank, hob]
      split_ifs <;> omega
    omega
  · exact False.elim (buggy_no_asyncOrigin x a ha th inst ag sl hoa)

private theorem buggy_no_releasePattern {first write : Nat} :
    ¬ buggyGraph.ordinaryReleasePattern first write := by
  rintro (⟨_, _, event, he, hr⟩ | ⟨_, _, ⟨event, he, hf⟩ | ⟨_, event, _, _, he, _, _, hr⟩⟩)
  · rw [buggy_no_release first event he] at hr; cases hr
  · have hform := buggy_all_events_form first event he
    dsimp only [BuggyEventForm] at hform
    rcases event with ⟨o, k⟩
    cases k <;> simp_all [Event.releaseFence]
  · rw [buggy_no_release first event he] at hr; cases hr

private theorem buggy_no_asyncEffect {issue effect : Nat} :
    ¬ buggyGraph.asyncEffectOf issue effect := by
  rintro ⟨_, _, _, hi, _⟩
  rw [buggy_no_asyncIssue] at hi; cases hi

theorem idRank_base_lt {x y : Nat} (h : buggyWitness.base buggyObserved x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  change buggyGraph.wgmmaAwareBaseCausality buggyWitness.barriers buggyWitness.mbarriers x y at h
  have hcopy : ∀ a b, buggyGraph.copyAwareOrder buggyWitness.barriers buggyWitness.mbarriers a b →
      idRank buggyBaseGraph a < idRank buggyBaseGraph b := by
    intro a b hab
    rcases hab with hord | hacq | hmb | hiss | hcrw | hgrp
    · rcases hord with hsc | hbar | hrel | hcomp
      · exact False.elim hsc
      · exact idRank_barrierSW_lt hbar
      · obtain ⟨w, _, hrp, _⟩ := hrel
        exact False.elim (buggy_no_releasePattern hrp)
      · exact idRank_completionSW_lt hcomp
    · obtain ⟨w, _, hrp, _⟩ := hacq
      rcases hrp with hrel | ⟨issue, _, he, _⟩
      · exact False.elim (buggy_no_releasePattern hrel)
      · exact False.elim (buggy_no_asyncEffect he)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hm, _⟩ := hmb
      rw [buggy_no_mbarrier] at hm; cases hm
    · exact False.elim (buggy_no_asyncEffect hiss.1)
    · obtain ⟨_, _, _, _, _, hi, _⟩ := hcrw
      rw [buggy_no_asyncIssue] at hi; cases hi
    · obtain ⟨_, _, _, _, _, _, hw, _⟩ := hgrp
      rw [buggy_no_asyncWait] at hw; cases hw
  have hwgm : ∀ a b, buggyGraph.wgmmaProxyFenceOrder a b →
      idRank buggyBaseGraph a < idRank buggyBaseGraph b := by
    rintro a b ⟨_, event, fence, _, _, _, he, hkind, _⟩
    exact False.elim (buggy_no_proxyKind a event he fence hkind)
  have hcb_lt : ∀ a b, buggyGraph.copyAwareBaseCausality buggyWitness.barriers buggyWitness.mbarriers a b →
      idRank buggyBaseGraph a < idRank buggyBaseGraph b := by
    intro a b hcb
    induction hcb with
    | edge he =>
      rcases he with hpo | hco
      · exact idRank_po_lt hpo
      · exact hcopy _ _ hco
    | tail _ he ih =>
      apply Nat.lt_trans ih
      rcases he with hpo | hco
      · exact idRank_po_lt hpo
      · exact hcopy _ _ hco
  induction h with
  | edge he =>
    rcases he with hcb | hwp
    · exact hcb_lt _ _ hcb
    · exact hwgm _ _ hwp
  | tail _ he ih =>
    apply Nat.lt_trans ih
    rcases he with hcb | hwp
    · exact hcb_lt _ _ hcb
    · exact hwgm _ _ hwp

theorem idRank_proxy_lt (b : PhysicalByte) {x y : Nat}
    (h : buggyGraph.proxyPreservedBaseFor (buggyWitness.base buggyObserved) b x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  rcases h with (hb | hd) | hc
  · obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := hb
    rcases hp with ⟨_, _, _, hbase⟩ | ⟨_, _, _, hbase⟩ | ⟨_, fence, hf, _⟩ |
        ⟨_, fence, hf, _⟩ | ⟨fence, _, hf, _⟩
    · exact idRank_base_lt hbase
    · exact idRank_base_lt hbase
    · obtain ⟨ev, _, _, he, hk, _⟩ := hf
      exact False.elim (buggy_no_proxyKind _ ev he _ hk)
    · obtain ⟨ev, _, _, he, hk, _⟩ := hf
      exact False.elim (buggy_no_proxyKind _ ev he _ hk)
    · obtain ⟨ev, _, _, he, hk, _⟩ := hf
      exact False.elim (buggy_no_proxyKind _ ev he _ hk)
  · obtain ⟨_, _, _, _, _, _, _, _, hf, _⟩ := hd
    obtain ⟨_, _, _, _, hpf, _⟩ := hf
    rw [buggy_no_proxyFence] at hpf; cases hpf
  · obtain ⟨_, _, _, _, first, finish, _, _, _, _, _, hbefore, hcomp, hafter⟩ := hc
    have hmid := idRank_completionSW_lt hcomp
    have hleft : idRank buggyBaseGraph x < idRank buggyBaseGraph finish := by
      rcases hbefore with rfl | hb
      · exact hmid
      · exact Nat.lt_trans (idRank_base_lt hb) hmid
    rcases hafter with rfl | ha
    · exact hleft
    · exact Nat.lt_trans hleft (idRank_base_lt ha)

theorem idRank_rf_lt {b : PhysicalByte} {w r : Nat}
    (h : buggyGraph.rf b (.event w) r) :
    idRank buggyBaseGraph w < idRank buggyBaseGraph r :=
  h.2.2.1

theorem idRank_co_lt {b : PhysicalByte} {w1 w2 : Nat}
    (h : buggyGraph.co b (.event w1) (.event w2)) :
    idRank buggyBaseGraph w1 < idRank buggyBaseGraph w2 :=
  h.2.2

theorem idRank_observation_lt {x y : Nat}
    (h : buggyGraph.toByteGraph.Observation buggyGraph.po x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  induction h with
  | direct _ hrf =>
    obtain ⟨b, hb⟩ := hrf
    exact idRank_rf_lt hb
  | throughRMW _ _ _ ih1 ih2 =>
    exact Nat.lt_trans ih1 ih2

theorem idRank_cause_lt (b : PhysicalByte) {x y : Nat}
    (h : buggyWitness.cause buggyObserved b x y) :
    idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
  change buggyGraph.wgmmaAwareCause buggyWitness.barriers buggyWitness.mbarriers b x y at h
  rw [ExecutionGraph.wgmmaAwareCause_iff_without_completions buggyGraph buggyWitness.barriers
    buggyWitness.mbarriers buggy_no_mbarrier buggy_no_asyncWait] at h
  rcases h with hp | ⟨m, ho, hp⟩
  · exact idRank_proxy_lt b hp
  · exact Nat.lt_trans (idRank_observation_lt ho) (idRank_proxy_lt b hp)

-- ============================================================================
-- 7. Write/Read Classification and MemoryAxioms
-- ============================================================================

private theorem access_atPhysical_iff {Byte : Type} (layout : Layout)
    (acc : MemoryAccess Byte) (byte : PhysicalByte) (v : Byte) :
    acc.atPhysical layout byte v ↔
      ∃ i : Fin acc.footprint.size,
        layout (acc.footprint.byteAt i) = some byte ∧ acc.payload i = v := by
  constructor
  · rintro ⟨addr, hat, hlay⟩
    dsimp only [MemoryAccess.atAddress] at hat
    split_ifs at hat with hcon
    · obtain ⟨hsp, hlo, hhi⟩ := hcon
      let i : Fin acc.footprint.size := ⟨addr.offset.toNat - acc.footprint.base.toNat, by omega⟩
      have hba : acc.footprint.byteAt i = addr := by
        rcases addr with ⟨sp, off⟩
        dsimp only at hsp hlo hhi
        simp only [Footprint.byteAt, i]
        have heq : BitVec.ofNat 64 (acc.footprint.base.toNat + (off.toNat - acc.footprint.base.toNat)) = off := by
          apply BitVec.eq_of_toNat_eq
          have hnob := acc.footprint.noWrap
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        exact congrArg₂ ByteAddress.mk hsp.symm heq
      exact ⟨i, hba ▸ hlay, Option.some.inj hat⟩
    all_goals cases hat
  · rintro ⟨i, hlay, rfl⟩
    exact ⟨acc.footprint.byteAt i, MemoryAccess.atAddress_byteAt acc i, hlay⟩

private theorem global_atPhysical_iff (p : Params)
    (hbound : ∀ buffer, p.base buffer + 256 ≤ 2^64)
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    (buf : Buffer) (t : Tid) (x : ℝ)
    (hnw : (BitVec.ofNat 64 (p.base buf + 4 * t.val)).toNat + 4 ≤ 2^64)
    (byte : PhysicalByte) (v : SymbolicByte) :
    (⟨⟨.global 0, BitVec.ofNat 64 (p.base buf + 4 * t.val), 4, by decide, hnw⟩,
      realBytes .f32 x⟩ : MemoryAccess SymbolicByte).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨buf.alloc, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 x i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    refine ⟨i, ?_, hv.symm⟩
    have ht := t.isLt; have hi : i.val < 4 := i.isLt; have hb := hbound buf
    have hlt64 : p.base buf + 4 * t.val < 2^64 := by omega
    have hmod : (p.base buf + 4 * t.val) % 2^64 = p.base buf + 4 * t.val := Nat.mod_eq_of_lt hlt64
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * t.val)).toNat + i.val) =
        BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, hmod]
      have hsum : p.base buf + 4 * t.val + i.val < 2^64 := by omega
      have h1 : (p.base buf + 4 * t.val + i.val) % 2^64 = p.base buf + 4 * t.val + i.val := Nat.mod_eq_of_lt hsum
      have h2 : (p.base buf + (4 * t.val + i.val)) % 2^64 = p.base buf + (4 * t.val + i.val) := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    have hmem : (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val))⟩ =
        some ⟨buf.alloc, 4 * t.val + i.val⟩ :=
      memory_global_buffer p hbound hdisj buf (4 * t.val + i.val) (by omega)
    simp only [Footprint.byteAt] at hlay
    rw [hadd, hmem] at hlay
    exact (Option.some.inj hlay).symm
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, rfl⟩
    have ht := t.isLt; have hi : i.val < 4 := i.isLt; have hb := hbound buf
    have hmod : (p.base buf + 4 * t.val) % 2^64 = p.base buf + 4 * t.val := Nat.mod_eq_of_lt (by omega)
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * t.val)).toNat + i.val) =
        BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, hmod]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [Footprint.byteAt]
    rw [hadd]
    exact memory_global_buffer p hbound hdisj buf (4 * t.val + i.val) (by omega)

private theorem shared_atPhysical_iff (p : Params) (off : Nat) (hoff : off < 8)
    (hoff4 : off + 4 ≤ 8) (x : ℝ)
    (hnw : (BitVec.ofNat 64 off).toNat + 4 ≤ 2^64)
    (byte : PhysicalByte) (v : SymbolicByte) :
    (⟨⟨.shared cta0, BitVec.ofNat 64 off, 4, by decide, hnw⟩,
      realBytes .f32 x⟩ : MemoryAccess SymbolicByte).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨5, off + i.val⟩ ∧ v = realBytes .f32 x i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    refine ⟨i, ?_, hv.symm⟩
    have hi : i.val < 4 := i.isLt
    have hlt : off + i.val < 8 := by omega
    have hm1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
    have hm2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
    simp only [Footprint.byteAt, memory, BitVec.toNat_ofNat] at hlay
    rw [hm1, hm2] at hlay
    split_ifs at hlay with hcond
    · exact (Option.some.inj hlay).symm
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, rfl⟩
    have hi : i.val < 4 := i.isLt
    have hlt : off + i.val < 8 := by omega
    have hm : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
    have hm2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
    simp only [Footprint.byteAt, memory, BitVec.toNat_ofNat]
    rw [hm, hm2]
    simp [hlt]

private theorem param_atPhysical_iff (p : Params) (slot : Fin 4)
    (byte : PhysicalByte) (v : SymbolicByte) :
    (buggyParamAccess slot).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 8, byte = ⟨4, 8 * slot.val + i.val⟩ ∧
        v = integerBytes 8 (parameterPointer demoParams slot.val) i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    refine ⟨i, ?_, hv.symm⟩
    have hres := parameter_byte_resolves p slot (parameterPointer demoParams slot.val) i
    simp [buggyParamAccess] at hlay hres
    rw [hres] at hlay
    exact (Option.some.inj hlay).symm
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, rfl⟩
    simpa [buggyParamAccess] using parameter_byte_resolves p slot (parameterPointer demoParams slot.val) i

private def writeSpec (w : Nat) (byte : PhysicalByte) (v : SymbolicByte) : Prop :=
  (∃ (t : Tid) (i : Fin 4), isWarpLeader t = true ∧
    buggyGraph.event? w = some (memStoreEvent t 45 (buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 0)) ∧
    byte = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧ v = realBytes .f32 0 i ∧
    idRank buggyBaseGraph w = 145) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b0 := if isWarpLeader t then 49 else 44
    let r0Val : ℝ := if t.val < 32 then 32 else 0
    buggyGraph.event? w = some (memStoreEvent t (b0 + 12) (buggyGlobalAccess .out0 t r0Val)) ∧
    byte = ⟨2, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 r0Val i ∧
    idRank buggyBaseGraph w = (if 32 ≤ t.val then 400 else 600) + (b0 + 12)) ∨
  (∃ (t : Tid) (i : Fin 4), isWarpLeader t = true ∧
    buggyGraph.event? w = some (memStoreEvent t 90 (buggySharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) 32)) ∧
    byte = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧ v = realBytes .f32 32 i ∧
    idRank buggyBaseGraph w = if 32 ≤ t.val then 490 else 690) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b1 := if isWarpLeader t then 92 else 82
    buggyGraph.event? w = some (memStoreEvent t (b1 + 13) (buggyGlobalAccess .out1 t 64)) ∧
    byte = ⟨3, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 64 i ∧
    idRank buggyBaseGraph w = 1000 + (b1 + 13))

private theorem buggy_writes_cases (w : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : buggyGraph.toByteGraph.writes w byte v) : writeSpec w byte v := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases he : buggyGraph.event? w with
  | none => simp [he] at hop
  | some ev =>
    simp only [he, Option.bind_some] at hop
    have hmem := (buggyObserved_events_mem ev).mp (List.mem_of_getElem? he)
    rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
    · subst hstart; simp [Event.memory?] at hop
    · have ht' := ht
      simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
        buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hst0) |
        (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hst1)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      all_goals
        try (cases hl : isWarpLeader t <;> simp [hl] at hst0 <;> subst hst0)
        try (cases hl : isWarpLeader t <;> simp [hl] at hst1 <;> subst hst1)
        first
        | (simp [Event.memory?, startEvent, shflBflyEvent, shflIdxEvent,
            barArriveEvent, barReturnEvent, exitEvent] at hop; done)
        | (simp [Event.memory?, memLoadEvent] at hop; rw [← hop] at hacc; cases hacc; done)
        | skip
      · simp only [Event.memory?, memStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc
        simp only [Option.some.injEq] at hacc
        rw [← hacc] at hat
        change (buggySharedAccess (if t.val < 32 then 0 else 4) _ 0).atPhysical (memory demoParams).layout byte v at hat
        rw [buggySharedAccess, shared_atPhysical_iff demoParams _ (by split_ifs <;> omega) (by split_ifs <;> omega)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : idRank buggyBaseGraph w = 145 := by
          simp only [idRank, show buggyBaseGraph.event? w = some _ from he, evRank, memStoreEvent, tidOfThreadId_thread]
          have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          simp [hm]
        exact Or.inl ⟨t, i, hl, he, rfl, rfl, hrk⟩
      · simp only [Event.memory?, memStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc
        simp only [Option.some.injEq] at hacc
        rw [← hacc] at hat
        change (buggyGlobalAccess .out0 t _).atPhysical (memory demoParams).layout byte v at hat
        rw [buggyGlobalAccess, global_atPhysical_iff demoParams demo_noWrap demo_disjoint .out0] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : idRank buggyBaseGraph w = (if 32 ≤ t.val then 400 else 600) + ((if isWarpLeader t then 49 else 44) + 12) := by
          simp only [idRank, show buggyBaseGraph.event? w = some _ from he, evRank, memStoreEvent, tidOfThreadId_thread]
          by_cases hl : isWarpLeader t = true
          · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
            simp [hl, hm]
          · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
            simp [hl, hm]
        exact Or.inr (Or.inl ⟨t, i, he, rfl, rfl, hrk⟩)
      · simp only [Event.memory?, memStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc
        simp only [Option.some.injEq] at hacc
        rw [← hacc] at hat
        change (buggySharedAccess (if t.val < 32 then 0 else 4) _ 32).atPhysical (memory demoParams).layout byte v at hat
        rw [buggySharedAccess, shared_atPhysical_iff demoParams _ (by split_ifs <;> omega) (by split_ifs <;> omega)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : idRank buggyBaseGraph w = if 32 ≤ t.val then 490 else 690 := by
          simp only [idRank, show buggyBaseGraph.event? w = some _ from he, evRank, memStoreEvent, tidOfThreadId_thread]
          have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          by_cases h32 : 32 ≤ t.val <;> simp [hm, h32]
        exact Or.inr (Or.inr (Or.inl ⟨t, i, hl, he, rfl, rfl, hrk⟩))
      · simp only [Event.memory?, memStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc
        simp only [Option.some.injEq] at hacc
        rw [← hacc] at hat
        change (buggyGlobalAccess .out1 t 64).atPhysical (memory demoParams).layout byte v at hat
        rw [buggyGlobalAccess, global_atPhysical_iff demoParams demo_noWrap demo_disjoint .out1] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : idRank buggyBaseGraph w = 1000 + ((if isWarpLeader t then 92 else 82) + 13) := by
          simp only [idRank, show buggyBaseGraph.event? w = some _ from he, evRank, memStoreEvent, tidOfThreadId_thread]
          by_cases hl : isWarpLeader t = true
          · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
            simp [hl, hm]
          · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
            simp [hl, hm]
        exact Or.inr (Or.inr (Or.inr ⟨t, i, he, rfl, rfl, hrk⟩))
    · subst hend; simp [Event.memory?] at hop
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      rcases hobs with ⟨site, _, rfl⟩
      simp [observerEvent, Event.memory?] at hop
      cases hop; cases hacc

private theorem mk_accessesAddress {g : ExecutionGraph SymbolicByte}
    (id : Nat) (ev : Event SymbolicByte) (m : MemoryOperation SymbolicByte)
    (he : g.event? id = some ev) (hm : ev.memory? = some m)
    (acc : MemoryAccess SymbolicByte) (hacc : m.read = some acc ∨ m.write = some acc)
    (i : Fin acc.footprint.size) (byte : PhysicalByte)
    (hlay : g.layoutAt id (acc.footprint.byteAt i) = some byte) :
    g.accessesAddress id (acc.footprint.byteAt i) byte :=
  ⟨hlay, m, acc, by simp [ExecutionGraph.memory?, he, hm], hacc, acc.footprint.at_mem i⟩

private theorem mk_sameAddress_cause (w1 w2 : Nat) (byte : PhysicalByte) (addr : ByteAddress)
    (hax : buggyGraph.accessesAddress w1 addr byte)
    (hay : buggyGraph.accessesAddress w2 addr byte)
    (hpx : buggyGraph.memoryProxy w1 .generic)
    (hpy : buggyGraph.memoryProxy w2 .generic)
    (hpo : buggyGraph.po w1 w2) :
    buggyWitness.cause buggyObserved byte w1 w2 := by
  have hcta : buggyGraph.sameCTA w1 w2 := by
    obtain ⟨px, py, hpx', hpy', hbef⟩ := hpo
    simp only [ExecutionGraph.programPoint] at hpx' hpy'
    cases h1 : buggyGraph.event? w1 with
    | none => simp [h1] at hpx'
    | some e1 =>
      cases h2 : buggyGraph.event? w2 with
      | none => simp [h2] at hpy'
      | some e2 =>
        simp only [h1, h2, Option.bind_some, Event.programPoint] at hpx' hpy'
        cases ho1 : e1.origin with
        | program p1 =>
          cases ho2 : e2.origin with
          | program p2 =>
            simp only [ho1, ho2, EventOrigin.programPoint, Option.some.injEq] at hpx' hpy'
            subst p1; subst p2
            exact ⟨e1, e2, px.thread, py.thread, h1, h2, by simp [ho1, EventOrigin.participant], by simp [ho2, EventOrigin.participant], congrArg ThreadId.cta hbef.1⟩
          | _ => simp [ho2, EventOrigin.programPoint] at hpy'
        | _ => simp [ho1, EventOrigin.programPoint] at hpx'
  have hbase : buggyWitness.base buggyObserved w1 w2 :=
    ExecutionGraph.po_into_wgmma_base buggyGraph buggyWitness.barriers buggyWitness.mbarriers hpo
  change buggyGraph.wgmmaAwareCause buggyWitness.barriers buggyWitness.mbarriers byte w1 w2
  rw [ExecutionGraph.wgmmaAwareCause_iff_without_completions buggyGraph buggyWitness.barriers
    buggyWitness.mbarriers buggy_no_mbarrier buggy_no_asyncWait]
  exact Or.inl (Or.inl (Or.inl ⟨addr, addr, .generic, .generic, hax, hay, hpx, hpy,
    Or.inr (Or.inl ⟨rfl, rfl, hcta, hbase⟩)⟩))

private theorem shared_byte_offset_unique (t1 t2 : Tid) (i1 i2 : Fin 4)
    (hl1 : isWarpLeader t1 = true) (hl2 : isWarpLeader t2 = true)
    (h : (⟨5, (if t1.val < 32 then 0 else 4) + i1.val⟩ : PhysicalByte) =
         ⟨5, (if t2.val < 32 then 0 else 4) + i2.val⟩) :
    t1 = t2 ∧ i1 = i2 := by
  have hm1 : t1.val % 32 = 0 := by simpa [isWarpLeader] using hl1
  have hm2 : t2.val % 32 = 0 := by simpa [isWarpLeader] using hl2
  have h1 := t1.isLt; have h2 := t2.isLt; have hi1 := i1.isLt; have hi2 := i2.isLt
  simp only [PhysicalByte.mk.injEq] at h
  have hoff := h.2
  have ht : t1.val = t2.val := by split_ifs at hoff <;> omega
  have hi : i1.val = i2.val := by split_ifs at hoff <;> omega
  exact ⟨Fin.ext ht, Fin.ext hi⟩

private theorem buggy_shared_layoutAt (id : Nat) (off : Nat) (hoff : off < 8) (hoff4 : off + 4 ≤ 8) (x : ℝ)
    (i : Fin 4) :
    buggyGraph.layoutAt id ((buggySharedAccess off hoff x).footprint.byteAt i) =
      some ⟨5, off + i.val⟩ := by
  have hi : i.val < 4 := i.isLt
  have hlt : off + i.val < 8 := by omega
  have hm1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
  have hm2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
  simp only [ExecutionGraph.layoutAt, buggyGraph, buggyWitness, ConsistencyWitness.graph,
    ObservedExecution.toGraph, buggyObserved, buggyKernel,
    buggySharedAccess, Footprint.byteAt, memory, BitVec.toNat_ofNat]
  rw [hm1, hm2]
  simp [hlt]

private theorem buggy_same_byte_writes_info {w1 w2 : Nat} {byte : PhysicalByte} {v1 v2 : SymbolicByte}
    (hw1 : buggyGraph.toByteGraph.writes w1 byte v1)
    (hw2 : buggyGraph.toByteGraph.writes w2 byte v2)
    (hne : w1 ≠ w2) :
    idRank buggyBaseGraph w1 ≠ idRank buggyBaseGraph w2 ∧
    (buggyWitness.cause buggyObserved byte w1 w2 ∨ buggyWitness.cause buggyObserved byte w2 w1) := by
  rcases buggy_writes_cases w1 byte v1 hw1 with
    ⟨t1, i1, hl1, he1, hb1, _, hrk1⟩ | ⟨t1, i1, he1, hb1, _, hrk1⟩ |
    ⟨t1, i1, hl1, he1, hb1, _, hrk1⟩ | ⟨t1, i1, he1, hb1, _, hrk1⟩ <;>
  rcases buggy_writes_cases w2 byte v2 hw2 with
    ⟨t2, i2, hl2, he2, hb2, _, hrk2⟩ | ⟨t2, i2, he2, hb2, _, hrk2⟩ |
    ⟨t2, i2, hl2, he2, hb2, _, hrk2⟩ | ⟨t2, i2, he2, hb2, _, hrk2⟩
  all_goals try (have hbeq := hb1.symm.trans hb2; simp at hbeq)
  · obtain ⟨rfl, rfl⟩ := shared_byte_offset_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    exact False.elim (hne (buggy_programPoints w1 w2 ⟨thread t1, 45, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, he1, memStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, he2, memStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  · obtain ⟨rfl, rfl⟩ := shared_byte_offset_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    refine ⟨by split_ifs at hrk2 <;> omega, Or.inl ?_⟩
    have hpo : buggyGraph.po w1 w2 := ⟨⟨thread t1, 45, 0, 0⟩, ⟨thread t1, 90, 0, 0⟩,
      by simp [ExecutionGraph.programPoint, he1, memStoreEvent, Event.programPoint, EventOrigin.programPoint],
      by simp [ExecutionGraph.programPoint, he2, memStoreEvent, Event.programPoint, EventOrigin.programPoint],
      ⟨rfl, Or.inl (by show 45 < 90; decide)⟩⟩
    let off := if t1.val < 32 then 0 else 4
    have hoff : off < 8 := by dsimp [off]; split_ifs <;> decide
    have hoff4 : off + 4 ≤ 8 := by dsimp [off]; split_ifs <;> decide
    let acc1 := buggySharedAccess off hoff 0
    let acc2 := buggySharedAccess off hoff 32
    have hax1 : buggyGraph.accessesAddress w1 (acc1.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      mk_accessesAddress w1 (memStoreEvent t1 45 acc1) ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc1⟩
        he1 (by simp [memStoreEvent, Event.memory?]) acc1 (Or.inr rfl) i1 _
        (buggy_shared_layoutAt w1 off hoff hoff4 0 i1)
    have hax2 : buggyGraph.accessesAddress w2 (acc2.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      mk_accessesAddress w2 (memStoreEvent t1 90 acc2) ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc2⟩
        he2 (by simp [memStoreEvent, Event.memory?]) acc2 (Or.inr rfl) i1 _
        (buggy_shared_layoutAt w2 off hoff hoff4 32 i1)
    have heqaddr : acc1.footprint.byteAt i1 = acc2.footprint.byteAt i1 := by
      simp [acc1, acc2, buggySharedAccess, Footprint.byteAt]
    rw [← heqaddr] at hax2
    rw [hb1]
    exact mk_sameAddress_cause w1 w2 _ _ hax1 hax2
      ⟨_, by simp [ExecutionGraph.memory?, he1, memStoreEvent, Event.memory?]; rfl, rfl⟩
      ⟨_, by simp [ExecutionGraph.memory?, he2, memStoreEvent, Event.memory?]; rfl, rfl⟩ hpo
  · have hbeq := hb1.symm.trans hb2
    simp only [PhysicalByte.mk.injEq, true_and] at hbeq
    have hi1 := i1.isLt; have hi2 := i2.isLt
    have ht : t1 = t2 := Fin.ext (by omega)
    subst t2
    exact False.elim (hne (buggy_programPoints w1 w2 ⟨thread t1, (if isWarpLeader t1 then 49 else 44) + 12, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, he1, memStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, he2, memStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  · obtain ⟨rfl, rfl⟩ := shared_byte_offset_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    refine ⟨by split_ifs at hrk1 <;> omega, Or.inr ?_⟩
    have hpo : buggyGraph.po w2 w1 := ⟨⟨thread t1, 45, 0, 0⟩, ⟨thread t1, 90, 0, 0⟩,
      by simp [ExecutionGraph.programPoint, he2, memStoreEvent, Event.programPoint, EventOrigin.programPoint],
      by simp [ExecutionGraph.programPoint, he1, memStoreEvent, Event.programPoint, EventOrigin.programPoint],
      ⟨rfl, Or.inl (by show 45 < 90; decide)⟩⟩
    let off := if t1.val < 32 then 0 else 4
    have hoff : off < 8 := by dsimp [off]; split_ifs <;> decide
    have hoff4 : off + 4 ≤ 8 := by dsimp [off]; split_ifs <;> decide
    let acc2 := buggySharedAccess off hoff 0
    let acc1 := buggySharedAccess off hoff 32
    have hax2 : buggyGraph.accessesAddress w2 (acc2.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      mk_accessesAddress w2 (memStoreEvent t1 45 acc2) ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc2⟩
        he2 (by simp [memStoreEvent, Event.memory?]) acc2 (Or.inr rfl) i1 _
        (buggy_shared_layoutAt w2 off hoff hoff4 0 i1)
    have hax1 : buggyGraph.accessesAddress w1 (acc1.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      mk_accessesAddress w1 (memStoreEvent t1 90 acc1) ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc1⟩
        he1 (by simp [memStoreEvent, Event.memory?]) acc1 (Or.inr rfl) i1 _
        (buggy_shared_layoutAt w1 off hoff hoff4 32 i1)
    have heqaddr : acc2.footprint.byteAt i1 = acc1.footprint.byteAt i1 := by
      simp [acc1, acc2, buggySharedAccess, Footprint.byteAt]
    rw [← heqaddr] at hax1
    rw [hb1]
    exact mk_sameAddress_cause w2 w1 _ _ hax2 hax1
      ⟨_, by simp [ExecutionGraph.memory?, he2, memStoreEvent, Event.memory?]; rfl, rfl⟩
      ⟨_, by simp [ExecutionGraph.memory?, he1, memStoreEvent, Event.memory?]; rfl, rfl⟩ hpo
  · obtain ⟨rfl, rfl⟩ := shared_byte_offset_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    exact False.elim (hne (buggy_programPoints w1 w2 ⟨thread t1, 90, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, he1, memStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, he2, memStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  · have hbeq := hb1.symm.trans hb2
    simp only [PhysicalByte.mk.injEq, true_and] at hbeq
    have hi1 := i1.isLt; have hi2 := i2.isLt
    have ht : t1 = t2 := Fin.ext (by omega)
    subst t2
    exact False.elim (hne (buggy_programPoints w1 w2 ⟨thread t1, (if isWarpLeader t1 then 92 else 82) + 13, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, he1, memStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, he2, memStoreEvent, Event.programPoint, EventOrigin.programPoint])))

private def readSpec (r : Nat) (byte : PhysicalByte) (v : SymbolicByte) : Prop :=
  (∃ (t : Tid) (slot : Fin 4) (i : Fin 8),
    byte = ⟨4, 8 * slot.val + i.val⟩ ∧ v = integerBytes 8 (parameterPointer demoParams slot.val) i ∧
    idRank buggyBaseGraph r = 101 + slot.val) ∨
  (∃ (t : Tid) (i : Fin 4),
    byte = ⟨0, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 0 i ∧
    idRank buggyBaseGraph r = 110) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b0 := if isWarpLeader t then 49 else 44
    let r0Val : ℝ := if t.val < 32 then 32 else 0
    byte = ⟨5, 4 + i.val⟩ ∧ v = realBytes .f32 r0Val i ∧
    idRank buggyBaseGraph r = (if 32 ≤ t.val then 400 else 600) + (b0 + 1)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b0 := if isWarpLeader t then 49 else 44
    byte = ⟨5, i.val⟩ ∧ v = realBytes .f32 0 i ∧
    idRank buggyBaseGraph r = (if 32 ≤ t.val then 400 else 600) + (b0 + 2)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b0 := if isWarpLeader t then 49 else 44
    byte = ⟨1, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 1 i ∧
    idRank buggyBaseGraph r = (if 32 ≤ t.val then 400 else 600) + (b0 + 15)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b1 := if isWarpLeader t then 92 else 82
    byte = ⟨5, 4 + i.val⟩ ∧ v = realBytes .f32 32 i ∧
    idRank buggyBaseGraph r = 1000 + (b1 + 1)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b1 := if isWarpLeader t then 92 else 82
    byte = ⟨5, i.val⟩ ∧ v = realBytes .f32 32 i ∧
    idRank buggyBaseGraph r = 1000 + (b1 + 2)) ∨
  (∃ site : GlobalObservationSite, site ∈ observationSites demoParams ∧
    byte = site.physical ∧ v = counterObserved site.physical ∧
    idRank buggyBaseGraph r = 2100)

private theorem buggy_reads_cases (r : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : buggyGraph.toByteGraph.reads r byte v) : readSpec r byte v := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases he : buggyGraph.event? r with
  | none => simp [he] at hop
  | some ev =>
    simp only [he, Option.bind_some] at hop
    have hmem := (buggyObserved_events_mem ev).mp (List.mem_of_getElem? he)
    rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
    · subst hstart; simp [Event.memory?] at hop
    · simp only [buggyThreadEvents, buggyPreBar0Events, buggyPostBar0ToBar1Events,
        buggyPostBar1Events, buggyRound0BflyEvents, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)) | hst0) |
        (((rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)) | hst1)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      all_goals
        try (cases hl : isWarpLeader t <;> simp [hl] at hst0 <;> subst hst0)
        try (cases hl : isWarpLeader t <;> simp [hl] at hst1 <;> subst hst1)
        first
        | (simp [Event.memory?, startEvent, shflBflyEvent, shflIdxEvent,
            barArriveEvent, barReturnEvent, exitEvent] at hop; done)
        | (simp [Event.memory?, memStoreEvent] at hop; rw [← hop] at hacc; cases hacc; done)
        | skip
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggyParamAccess 0).atPhysical (memory demoParams).layout byte v at hat
        rw [param_atPhysical_iff] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 0, i, rfl, rfl, by simp [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]; split_ifs <;> omega⟩
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggyParamAccess 1).atPhysical (memory demoParams).layout byte v at hat
        rw [param_atPhysical_iff] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 1, i, rfl, rfl, by simp [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]; split_ifs <;> omega⟩
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggyParamAccess 2).atPhysical (memory demoParams).layout byte v at hat
        rw [param_atPhysical_iff] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 2, i, rfl, rfl, by simp [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]; split_ifs <;> omega⟩
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggyParamAccess 3).atPhysical (memory demoParams).layout byte v at hat
        rw [param_atPhysical_iff] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 3, i, rfl, rfl, by simp [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]; split_ifs <;> omega⟩
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggyGlobalAccess .in0 t 0).atPhysical (memory demoParams).layout byte v at hat
        rw [buggyGlobalAccess, global_atPhysical_iff demoParams demo_noWrap demo_disjoint .in0] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨t, i, rfl, rfl, by simp [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]; split_ifs <;> omega⟩)
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggySharedAccess 4 _ _).atPhysical (memory demoParams).layout byte v at hat
        rw [buggySharedAccess, shared_atPhysical_iff demoParams 4 (by decide) (by decide)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        refine Or.inr (Or.inr (Or.inl ⟨t, i, rfl, rfl, ?_⟩))
        simp only [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]
        by_cases hl : isWarpLeader t = true
        · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
        · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggySharedAccess 0 _ 0).atPhysical (memory demoParams).layout byte v at hat
        rw [buggySharedAccess, shared_atPhysical_iff demoParams 0 (by decide) (by decide)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, by simpa using rfl, rfl, ?_⟩)))
        simp only [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]
        by_cases hl : isWarpLeader t = true
        · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
        · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggyGlobalAccess .in1 t 1).atPhysical (memory demoParams).layout byte v at hat
        rw [buggyGlobalAccess, global_atPhysical_iff demoParams demo_noWrap demo_disjoint .in1] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, rfl, rfl, ?_⟩))))
        simp only [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]
        by_cases hl : isWarpLeader t = true
        · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          have hge : 64 ≤ 92 := by decide
          have hgt : 49 < 64 := by decide
          simp [hl, hm, hge, hgt]
        · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggySharedAccess 4 _ 32).atPhysical (memory demoParams).layout byte v at hat
        rw [buggySharedAccess, shared_atPhysical_iff demoParams 4 (by decide) (by decide)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, rfl, rfl, ?_⟩)))))
        simp only [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]
        by_cases hl : isWarpLeader t = true
        · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
        · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
      · simp only [Event.memory?, memLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (buggySharedAccess 0 _ 32).atPhysical (memory demoParams).layout byte v at hat
        rw [buggySharedAccess, shared_atPhysical_iff demoParams 0 (by decide) (by decide)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, by simpa using rfl, rfl, ?_⟩))))))
        simp only [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, memLoadEvent, tidOfThreadId_thread]
        by_cases hl : isWarpLeader t = true
        · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
        · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
          simp [hl, hm]
    · subst hend; simp [Event.memory?] at hop
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      rcases hobs with ⟨site, hsite, rfl⟩
      simp only [observerEvent, Event.memory?, Option.some.injEq] at hop
      rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
      have hres := buggyObserved.domain.resolved site hsite
      have hu := observer_access_physical_unique (memory demoParams).layout site
        (buggyObserved.observed site.physical) byte v hres hat
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨site, hsite, hu.1, hu.2, ?_⟩))))))
      simp [idRank, show buggyBaseGraph.event? r = some _ from he, evRank, observerEvent]

private theorem buggy_read_write_distinct_rank {r w : Nat} {byte : PhysicalByte} {vr vw : SymbolicByte}
    (hr : buggyGraph.toByteGraph.reads r byte vr)
    (hw : buggyGraph.toByteGraph.writes w byte vw) :
    idRank buggyBaseGraph r ≠ idRank buggyBaseGraph w := by
  intro heq
  rcases buggy_reads_cases r byte vr hr with
    ⟨t, sl, i, _, _, hrk⟩ | ⟨t, i, _, _, hrk⟩ | ⟨t, i, _, _, hrk⟩ |
    ⟨t, i, _, _, hrk⟩ | ⟨t, i, _, _, hrk⟩ | ⟨t, i, _, _, hrk⟩ |
    ⟨t, i, _, _, hrk⟩ | ⟨site, _, _, _, hrk⟩ <;>
  rcases buggy_writes_cases w byte vw hw with
    ⟨tw, iw, _, _, _, _, hrkw⟩ | ⟨tw, iw, _, _, _, hrkw⟩ |
    ⟨tw, iw, _, _, _, _, hrkw⟩ | ⟨tw, iw, _, _, _, hrkw⟩ <;>
  (try split_ifs at hrk) <;> (try split_ifs at hrkw) <;> omega

theorem idRank_fr_lt {b : PhysicalByte} {r w : Nat}
    (h : buggyGraph.toByteGraph.fr b r w) :
    idRank buggyBaseGraph r < idRank buggyBaseGraph w := by
  obtain ⟨s, hrf, hco⟩ := h
  obtain ⟨vr, hvr⟩ := hrf.1
  obtain ⟨_, vw, hweq, hww⟩ := hco.2.1
  injection hweq with hwwid
  subst hwwid
  have hne := buggy_read_write_distinct_rank hvr hww
  cases s with
  | initial =>
    have hlt := hrf.2.2 _ _ hww
    exact hlt
  | event w0 =>
    have hlt1 : idRank buggyBaseGraph w0 < idRank buggyBaseGraph r := hrf.2.2.1
    have hco_lt : idRank buggyBaseGraph w0 < idRank buggyBaseGraph w := hco.2.2
    by_contra hle
    have hlt2 : idRank buggyBaseGraph w < idRank buggyBaseGraph r := by omega
    have hmax := hrf.2.2.2 _ _ hww hlt2
    omega

private theorem buggy_readSourceLaw :
    buggyGraph.toByteGraph.ReadSourceLaw buggyGraph.po (buggyWitness.cause buggyObserved) := by
  intro r byte ⟨vr, hr⟩ _
  let elig := (List.range buggyBaseGraph.events.length).filter
    fun w => @decide ((∃ v, buggyBaseGraph.toByteGraph.writes w byte v) ∧ idRank buggyBaseGraph w < idRank buggyBaseGraph r)
      (Classical.propDecidable _)
  by_cases hemp : elig = []
  · refine ⟨.initial, ⟨counterInitial byte, rfl⟩, ⟨⟨vr, hr⟩, ⟨counterInitial byte, rfl⟩, ?_⟩, ?_⟩
    · intro w v hw
      have hbd : w < buggyBaseGraph.events.length := by
        obtain ⟨op, hop, _⟩ := hw
        simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
        cases he : buggyBaseGraph.event? w with
        | none => simp [he] at hop
        | some ev => exact (List.getElem?_eq_some_iff.mp he).1
      have hne := buggy_read_write_distinct_rank hr hw
      by_contra hnot
      have hmem : w ∈ elig := by
        simp only [elig, List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨hbd, ⟨v, hw⟩, by omega⟩
      rw [hemp] at hmem; cases hmem
    · intro s hs
      cases s with
      | initial => rfl
      | event w =>
        have hlt := hs.2.2.1
        obtain ⟨v, hw⟩ := hs.2.1
        have hbd : w < buggyBaseGraph.events.length := by
          obtain ⟨op, hop, _⟩ := hw
          simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
          cases he : buggyBaseGraph.event? w with
          | none => simp [he] at hop
          | some ev => exact (List.getElem?_eq_some_iff.mp he).1
        have hmem : w ∈ elig := by
          simp only [elig, List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact ⟨hbd, ⟨v, hw⟩, hlt⟩
        rw [hemp] at hmem; cases hmem
  · have hmax_all : ∀ l : List Nat, l ≠ [] →
        ∃ w ∈ l, ∀ w' ∈ l, idRank buggyBaseGraph w' ≤ idRank buggyBaseGraph w := by
      intro l hl
      induction l with
      | nil => contradiction
      | cons a tl ih =>
        cases tl with
        | nil => exact ⟨a, List.mem_cons_self, fun _ h => by simp at h; subst h; omega⟩
        | cons b tl' =>
          obtain ⟨m, hm1, hm2⟩ := ih (by simp)
          by_cases hcmp : idRank buggyBaseGraph a ≤ idRank buggyBaseGraph m
          · exact ⟨m, List.mem_cons_of_mem _ hm1, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact hcmp
              · exact hm2 x hxt⟩
          · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · have := hm2 x hxt; omega
    obtain ⟨w, hw_mem, hw_max⟩ := hmax_all elig hemp
    simp only [elig, List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)] at hw_mem
    obtain ⟨_, ⟨vw, hww⟩, hlt⟩ := hw_mem
    have hrf : buggyGraph.rf byte (.event w) r := by
      refine ⟨⟨vr, hr⟩, ⟨vw, hww⟩, hlt, ?_⟩
      intro w' vw' hww' hlt'
      have hbd : w' < buggyBaseGraph.events.length := by
        obtain ⟨op, hop, _⟩ := hww'
        simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
        cases he : buggyBaseGraph.event? w' with
        | none => simp [he] at hop
        | some ev => exact (List.getElem?_eq_some_iff.mp he).1
      exact hw_max w' (by
        simp only [elig, List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨hbd, ⟨vw', hww'⟩, hlt'⟩)
    refine ⟨.event w, ⟨vw, hww⟩, hrf, ?_⟩
    intro s hs
    cases s with
    | initial =>
      have hcontra := hs.2.2 w vw hww
      omega
    | event w' =>
      obtain ⟨vw', hww'⟩ := hs.2.1
      have hbd' : w' < buggyBaseGraph.events.length := by
        obtain ⟨op, hop, _⟩ := hww'
        simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
        cases he : buggyBaseGraph.event? w' with
        | none => simp [he] at hop
        | some ev => exact (List.getElem?_eq_some_iff.mp he).1
      have hle1 : idRank buggyBaseGraph w' ≤ idRank buggyBaseGraph w :=
        hw_max w' (by
          simp only [elig, List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)]
          exact ⟨hbd', ⟨vw', hww'⟩, hs.2.2.1⟩)
      have hle2 : idRank buggyBaseGraph w ≤ idRank buggyBaseGraph w' :=
        hs.2.2.2 w vw hww hlt
      have heq_rk : idRank buggyBaseGraph w' = idRank buggyBaseGraph w := by omega
      by_contra hne
      have hneq_id : w' ≠ w := fun h => hne (congrArg WriteSource.event h)
      exact (buggy_same_byte_writes_info hww' hww hneq_id).1 heq_rk

private theorem b_writes_of_store {t : Tid} {inst : Nat} {acc : MemoryAccess SymbolicByte} {w : Nat}
    (hw : buggyGraph.event? w = some (memStoreEvent t inst acc)) (byte : PhysicalByte) (v : SymbolicByte)
    (hat : acc.atPhysical (memory demoParams).layout byte v) :
    buggyGraph.toByteGraph.writes w byte v :=
  ⟨⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc⟩,
    by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw, memStoreEvent, Event.memory?],
    acc, rfl, hat⟩

private theorem exists_shared_write0 (t : Tid) (hl : isWarpLeader t = true) :
    ∃ w, buggyGraph.event? w = some (memStoreEvent t 45 (buggySharedAccess (if t.val < 32 then 0 else 4) (by by_cases h32 : t.val < 32 <;> simp [h32]) 0)) ∧
      (∀ (i : Fin 4), buggyGraph.toByteGraph.writes w ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ (realBytes .f32 0 i)) ∧
      idRank buggyBaseGraph w = 145 := by
  have hmem : memStoreEvent t 45 (buggySharedAccess (if t.val < 32 then 0 else 4) (by by_cases h32 : t.val < 32 <;> simp [h32]) 0) ∈ buggyThreadEvents t := by
    simp [buggyThreadEvents, buggyPreBar0Events, hl]
  obtain ⟨w, hw⟩ := buggy_event_of_thread_mem t _ hmem
  refine ⟨w, hw, fun i => b_writes_of_store hw _ _ ?_, ?_⟩
  · change (buggySharedAccess (if t.val < 32 then 0 else 4) _ 0).atPhysical (memory demoParams).layout _ _
    rw [buggySharedAccess, shared_atPhysical_iff demoParams _ (by by_cases h32 : t.val < 32 <;> simp [h32]) (by by_cases h32 : t.val < 32 <;> simp [h32])]
    exact ⟨i, rfl, rfl⟩
  · simp only [idRank, show buggyBaseGraph.event? w = some _ from hw, evRank, memStoreEvent, tidOfThreadId_thread]
    have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
    simp [hm]

private theorem exists_shared_write1 (t : Tid) (hl : isWarpLeader t = true) :
    ∃ w, buggyGraph.event? w = some (memStoreEvent t 90 (buggySharedAccess (if t.val < 32 then 0 else 4) (by by_cases h32 : t.val < 32 <;> simp [h32]) 32)) ∧
      (∀ (i : Fin 4), buggyGraph.toByteGraph.writes w ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ (realBytes .f32 32 i)) ∧
      idRank buggyBaseGraph w = if 32 ≤ t.val then 490 else 690 := by
  have hmem : memStoreEvent t 90 (buggySharedAccess (if t.val < 32 then 0 else 4) (by by_cases h32 : t.val < 32 <;> simp [h32]) 32) ∈ buggyThreadEvents t := by
    simp [buggyThreadEvents, buggyPostBar0ToBar1Events, hl]
  obtain ⟨w, hw⟩ := buggy_event_of_thread_mem t _ hmem
  refine ⟨w, hw, fun i => b_writes_of_store hw _ _ ?_, ?_⟩
  · change (buggySharedAccess (if t.val < 32 then 0 else 4) _ 32).atPhysical (memory demoParams).layout _ _
    rw [buggySharedAccess, shared_atPhysical_iff demoParams _ (by by_cases h32 : t.val < 32 <;> simp [h32]) (by by_cases h32 : t.val < 32 <;> simp [h32])]
    exact ⟨i, rfl, rfl⟩
  · simp only [idRank, show buggyBaseGraph.event? w = some _ from hw, evRank, memStoreEvent, tidOfThreadId_thread]
    have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
    by_cases h32 : 32 ≤ t.val <;> simp [hm, h32]

private theorem exists_global_out0_write (t : Tid) :
    let b0 := if isWarpLeader t then 49 else 44
    let r0Val : ℝ := if t.val < 32 then 32 else 0
    ∃ w, (∀ (i : Fin 4), buggyGraph.toByteGraph.writes w ⟨2, 4 * t.val + i.val⟩ (realBytes .f32 r0Val i)) ∧
      idRank buggyBaseGraph w = (if 32 ≤ t.val then 400 else 600) + (b0 + 12) := by
  have hmem : memStoreEvent t ((if isWarpLeader t then 49 else 44) + 12)
      (buggyGlobalAccess .out0 t (if t.val < 32 then 32 else 0)) ∈ buggyThreadEvents t := by
    simp [buggyThreadEvents, buggyPostBar0ToBar1Events]
  obtain ⟨w, hw⟩ := buggy_event_of_thread_mem t _ hmem
  refine ⟨w, fun i => b_writes_of_store hw _ _ ?_, ?_⟩
  · change (buggyGlobalAccess .out0 t _).atPhysical (memory demoParams).layout _ _
    rw [buggyGlobalAccess, global_atPhysical_iff demoParams demo_noWrap demo_disjoint .out0]
    exact ⟨i, rfl, rfl⟩
  · simp only [idRank, show buggyBaseGraph.event? w = some _ from hw, evRank, memStoreEvent, tidOfThreadId_thread]
    by_cases hl : isWarpLeader t = true
    · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
      simp [hl, hm]
    · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
      simp [hl, hm]

private theorem exists_global_out1_write (t : Tid) :
    let b1 := if isWarpLeader t then 92 else 82
    ∃ w, (∀ (i : Fin 4), buggyGraph.toByteGraph.writes w ⟨3, 4 * t.val + i.val⟩ (realBytes .f32 64 i)) ∧
      idRank buggyBaseGraph w = 1000 + (b1 + 13) := by
  have hmem : memStoreEvent t ((if isWarpLeader t then 92 else 82) + 13)
      (buggyGlobalAccess .out1 t 64) ∈ buggyThreadEvents t := by
    simp [buggyThreadEvents, buggyPostBar1Events]
  obtain ⟨w, hw⟩ := buggy_event_of_thread_mem t _ hmem
  refine ⟨w, fun i => b_writes_of_store hw _ _ ?_, ?_⟩
  · change (buggyGlobalAccess .out1 t 64).atPhysical (memory demoParams).layout _ _
    rw [buggyGlobalAccess, global_atPhysical_iff demoParams demo_noWrap demo_disjoint .out1]
    exact ⟨i, rfl, rfl⟩
  · simp only [idRank, show buggyBaseGraph.event? w = some _ from hw, evRank, memStoreEvent, tidOfThreadId_thread]
    by_cases hl : isWarpLeader t = true
    · have hm : t.val % 32 = 0 := by simpa [isWarpLeader] using hl
      simp [hl, hm]
    · have hm : t.val % 32 ≠ 0 := by simpa [isWarpLeader] using hl
      simp [hl, hm]

private theorem buggyBase_sourceValue_iff {b : PhysicalByte} {s : WriteSource} {v : SymbolicByte} :
    buggyBaseGraph.toByteGraph.sourceValue b s v ↔ buggyGraph.toByteGraph.sourceValue b s v := by
  cases s <;> rfl

private theorem buggy_valueAgreement :
    buggyGraph.toByteGraph.ValueAgreement buggyGraph.po (buggyWitness.cause buggyObserved) := by
  intro r byte s vr hr _ hrf
  rcases buggy_reads_cases r byte vr hr with
    ⟨tr, sl, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ |
    ⟨tr, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ |
    ⟨tr, i, rfl, rfl, hrk⟩ | ⟨site, hsite, rfl, rfl, hrk⟩
  · -- param
    cases s with
    | initial =>
      simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, buggyGraph, buggyWitness,
        ConsistencyWitness.graph, ObservedExecution.toGraph, buggyObserved, buggyKernel, memory]
      exact counter_pre.parameterBytes sl i
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      rcases buggy_writes_cases w ⟨4, 8 * sl.val + i.val⟩ vw hww with
        ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
  · -- in0
    cases s with
    | initial =>
      simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, buggyGraph, buggyWitness,
        ConsistencyWitness.graph, ObservedExecution.toGraph, buggyObserved, buggyKernel, memory]
      simpa [counterA0] using counter_pre.input0 tr i
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      rcases buggy_writes_cases w ⟨0, 4 * tr.val + i.val⟩ vw hww with
        ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
  · -- R0 ld.shared scratch[1] (`⟨5, 4 + i⟩`)
    obtain ⟨w0, _, hw0, hrkw0⟩ := exists_shared_write0 ⟨32, by decide⟩ (by decide)
    obtain ⟨w1, _, hw1, hrkw1⟩ := exists_shared_write1 ⟨32, by decide⟩ (by decide)
    have h490 : idRank buggyBaseGraph w1 = 490 := by simpa using hrkw1
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w0 _ (hw0 i)
      rw [hrkw0] at hcontra
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := buggyBase_sourceValue_iff.mp hww
      have hmax0 := hrf.2.2.2 w0 _ (hw0 i)
      have hmax1 := hrf.2.2.2 w1 _ (hw1 i)
      rcases buggy_writes_cases w ⟨5, 4 + i.val⟩ vw hww with
        ⟨tw, iw, hlw, _, hb, hv, hrkw⟩ | ⟨_, _, _, hb, _⟩ |
        ⟨tw, iw, hlw, _, hb, hv, hrkw⟩ | ⟨_, _, _, hb, _⟩
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw32 : tw.val ≥ 32 := by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        by_cases ht32 : 32 ≤ tr.val
        · have hnot : ¬ (tr.val < 32) := by omega
          simpa [hnot, hv] using hww'
        · have hrlt : idRank buggyBaseGraph w1 < idRank buggyBaseGraph r := by
            rw [h490]; simp [ht32] at hrk; split_ifs at hrk <;> omega
          have := hmax1 hrlt
          omega
      · simp at hb
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw32 : tw.val ≥ 32 := by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        by_cases ht32 : 32 ≤ tr.val
        · have hlt := hrf.2.2.1
          simp [htw32] at hrkw
          simp [ht32] at hrk
          split_ifs at hrk <;> omega
        · have hlt32 : tr.val < 32 := by omega
          simpa [hlt32, hv] using hww'
      · simp at hb
  · -- R0 ld.shared scratch[0] (`⟨5, i⟩`)
    obtain ⟨w0, _, hw0, hrkw0⟩ := exists_shared_write0 ⟨0, by decide⟩ (by decide)
    have hw0' : ∀ i : Fin 4, buggyGraph.toByteGraph.writes w0 ⟨5, i.val⟩ (realBytes .f32 0 i) := fun j =>
      by simpa using hw0 j
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w0 _ (hw0' i)
      rw [hrkw0] at hcontra
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := buggyBase_sourceValue_iff.mp hww
      rcases buggy_writes_cases w ⟨5, i.val⟩ vw hww with
        ⟨tw, iw, hlw, _, hb, hv, hrkw⟩ | ⟨_, _, _, hb, _⟩ |
        ⟨tw, iw, hlw, _, hb, hv, hrkw⟩ | ⟨_, _, _, hb, _⟩
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        simpa [hv] using hww'
      · simp at hb
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw0 : ¬ (32 ≤ tw.val) := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeader] using hlw
          have hlt := tw.isLt; have := iw.isLt; have := i.isLt
          split_ifs at hb <;> omega
        have hlt := hrf.2.2.1
        simp [htw0] at hrkw
        split_ifs at hrk <;> omega
      · simp at hb
  · -- in1
    cases s with
    | initial =>
      simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, buggyGraph, buggyWitness,
        ConsistencyWitness.graph, ObservedExecution.toGraph, buggyObserved, buggyKernel, memory]
      simpa [counterA1] using counter_pre.input1 tr i
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      rcases buggy_writes_cases w ⟨1, 4 * tr.val + i.val⟩ vw hww with
        ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
  · -- R1 ld.shared scratch[1] (`⟨5, 4 + i⟩`)
    obtain ⟨w1, _, hw1, hrkw1⟩ := exists_shared_write1 ⟨32, by decide⟩ (by decide)
    have h490 : idRank buggyBaseGraph w1 = 490 := by simpa using hrkw1
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w1 _ (hw1 i)
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := buggyBase_sourceValue_iff.mp hww
      have hmax1 := hrf.2.2.2 w1 _ (hw1 i)
      rcases buggy_writes_cases w ⟨5, 4 + i.val⟩ vw hww with
        ⟨_, _, _, _, _, _, hrkw⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, iw, _, _, hb, hv, _⟩ | ⟨_, _, _, hb, _⟩
      · have hrlt : idRank buggyBaseGraph w1 < idRank buggyBaseGraph r := by
          rw [h490]; split_ifs at hrk <;> omega
        have := hmax1 hrlt; omega
      · simp at hb
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        simpa [hv] using hww'
      · simp at hb
  · -- R1 ld.shared scratch[0] (`⟨5, i⟩`)
    obtain ⟨w1, _, hw1, hrkw1⟩ := exists_shared_write1 ⟨0, by decide⟩ (by decide)
    have h690 : idRank buggyBaseGraph w1 = 690 := by simpa using hrkw1
    have hw1' : ∀ i : Fin 4, buggyGraph.toByteGraph.writes w1 ⟨5, i.val⟩ (realBytes .f32 32 i) := fun j =>
      by simpa using hw1 j
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w1 _ (hw1' i)
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := buggyBase_sourceValue_iff.mp hww
      have hmax1 := hrf.2.2.2 w1 _ (hw1' i)
      rcases buggy_writes_cases w ⟨5, i.val⟩ vw hww with
        ⟨_, _, _, _, _, _, hrkw⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, iw, _, _, hb, hv, _⟩ | ⟨_, _, _, hb, _⟩
      · have hrlt : idRank buggyBaseGraph w1 < idRank buggyBaseGraph r := by
          rw [h690]; split_ifs at hrk <;> omega
        have := hmax1 hrlt; omega
      · simp at hb
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        simpa [hv] using hww'
      · simp at hb
  · -- observer
    simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsite
    rcases hsite with ⟨b, o, rfl⟩
    fin_cases b
    · -- in0
      cases s with
      | initial =>
        simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, buggyGraph, buggyWitness,
          ConsistencyWitness.graph, ObservedExecution.toGraph, buggyObserved, buggyKernel, memory,
          counterObserved, o.isLt, counterInitial, realBytes_zero]
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        rcases buggy_writes_cases w ⟨0, o.val⟩ vw hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
    · -- in1
      cases s with
      | initial =>
        simp [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, buggyGraph, buggyWitness,
          ConsistencyWitness.graph, ObservedExecution.toGraph, buggyObserved, buggyKernel, memory,
          counterObserved, o.isLt, counterInitial, counterA1]
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        rcases buggy_writes_cases w ⟨1, o.val⟩ vw hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
    · -- out0
      let tw : Tid := ⟨o.val / 4, by omega⟩
      let iw : Fin 4 := ⟨o.val % 4, Nat.mod_lt _ (by decide)⟩
      have ho : o.val = 4 * tw.val + iw.val := by simp [tw, iw]; omega
      obtain ⟨w0, hw0, hrkw0⟩ := exists_global_out0_write tw
      have hw0' : buggyGraph.toByteGraph.writes w0 ⟨2, o.val⟩ (realBytes .f32 (if tw.val < 32 then 32 else 0) iw) := by
        simpa [ho] using hw0 iw
      cases s with
      | initial =>
        have hcontra := hrf.2.2 w0 _ hw0'
        split_ifs at hrkw0 <;> omega
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        have hww' := buggyBase_sourceValue_iff.mp hww
        rcases buggy_writes_cases w ⟨2, o.val⟩ vw hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨tw', iw', _, hb, hv, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩
        · simp at hb
        · simp only [PhysicalByte.mk.injEq, true_and] at hb
          have hteq : tw' = tw := Fin.ext (by have := iw'.isLt; simp [tw]; omega)
          have hieq : iw' = iw := Fin.ext (by have := iw'.isLt; simp [iw]; omega)
          subst tw'; subst iw'
          have hco : counterObserved ⟨2, o.val⟩ = realBytes .f32 (if tw.val < 32 then 32 else 0) iw := by
            simp [counterObserved, o.isLt, tw, iw]; rfl
          rw [hco, ← hv]
          exact hww'
        · simp at hb
        · simp at hb
    · -- out1
      let tw : Tid := ⟨o.val / 4, by omega⟩
      let iw : Fin 4 := ⟨o.val % 4, Nat.mod_lt _ (by decide)⟩
      have ho : o.val = 4 * tw.val + iw.val := by simp [tw, iw]; omega
      obtain ⟨w1, hw1, hrkw1⟩ := exists_global_out1_write tw
      have hw1' : buggyGraph.toByteGraph.writes w1 ⟨3, o.val⟩ (realBytes .f32 64 iw) := by
        simpa [ho] using hw1 iw
      cases s with
      | initial =>
        have hcontra := hrf.2.2 w1 _ hw1'
        split_ifs at hrkw1 <;> omega
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        have hww' := buggyBase_sourceValue_iff.mp hww
        rcases buggy_writes_cases w ⟨3, o.val⟩ vw hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨tw', iw', _, hb, hv, _⟩
        · simp at hb
        · simp at hb
        · simp at hb
        · simp only [PhysicalByte.mk.injEq, true_and] at hb
          have hieq : iw' = iw := Fin.ext (by have := iw'.isLt; simp [iw]; omega)
          subst iw'
          have hco : counterObserved ⟨3, o.val⟩ = realBytes .f32 64 iw := by
            simp [counterObserved, o.isLt, iw]; rfl
          rw [hco, ← hv]
          exact hww'

theorem buggy_memory_laws :
    buggyGraph.toByteGraph.MemoryAxioms buggyGraph.po (buggyWitness.cause buggyObserved) := by
  intro _
  refine
    { sources := buggy_readSourceLaw
      values := buggy_valueAgreement
      coherenceStructure := ?_
      coherenceComparability := ?_
      coherenceRaces := ?_
      coherence := ?_
      singleCopy := ?_
      rmw := ?_
      scPerLocation := ?_
      readBeforeWrite := ?_
      writeBeforeRead := ?_ }
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro b s h
      cases s with
      | initial => exact h.2.2
      | event w => exact Nat.lt_irrefl _ h.2.2
    · intro b s t u hst htu
      refine ⟨hst.1, htu.2.1, ?_⟩
      cases s <;> cases t <;> cases u
      all_goals try exact False.elim hst.2.2
      all_goals try exact False.elim htu.2.2
      all_goals try exact trivial
      exact Nat.lt_trans hst.2.2 htu.2.2
    · intro b s t h
      refine ⟨h.1, ?_⟩
      rcases h.2.1 with ⟨w, v, rfl, hw⟩
      exact ⟨v, hw⟩
    · intro b w v hw
      exact ⟨⟨counterInitial b, rfl⟩, ⟨w, v, rfl, hw⟩, trivial⟩
  · intro b x y vx vy hne hx hy _
    rcases Nat.lt_trichotomy (idRank buggyBaseGraph x) (idRank buggyBaseGraph y) with hlt | heq | hgt
    · exact Or.inl ⟨⟨vx, hx⟩, ⟨y, vy, rfl, hy⟩, hlt⟩
    · exact False.elim ((buggy_same_byte_writes_info hx hy hne).1 heq)
    · exact Or.inr ⟨⟨vy, hy⟩, ⟨x, vx, rfl, hx⟩, hgt⟩
  · intro b x y hrace
    constructor <;> intro hco
    · obtain ⟨vx, hwx⟩ := hco.1
      obtain ⟨w', vy, heq, hwy⟩ := hco.2.1
      injection heq with hw'; subst w'
      have hne : x ≠ y := by intro h; subst h; exact Nat.lt_irrefl _ hco.2.2
      rcases (buggy_same_byte_writes_info hwx hwy hne).2 with hc | hc
      · exact hrace.2.1 hc
      · exact hrace.2.2.1 hc
    · obtain ⟨vy, hwy⟩ := hco.1
      obtain ⟨w', vx, heq, hwx⟩ := hco.2.1
      injection heq with hw'; subst w'
      have hne : x ≠ y := by intro h; subst h; exact Nat.lt_irrefl _ hco.2.2
      rcases (buggy_same_byte_writes_info hwx hwy hne).2 with hc | hc
      · exact hrace.2.1 hc
      · exact hrace.2.2.1 hc
  · intro x y b vx vy hwx hwy hc
    exact ⟨⟨vx, hwx⟩, ⟨y, vy, rfl, hwy⟩, idRank_cause_lt b hc⟩
  · intro r w b c s _ _ ⟨vw, hwc⟩ hrf hco hc_s
    have hlt1 := idRank_rf_lt hrf
    have hle : idRank buggyBaseGraph w ≤ idRank buggyBaseGraph w := le_rfl
    cases s with
    | initial =>
      have hlt2 := hc_s.2.2 w vw hwc
      omega
    | event w' =>
      have hco_lt : idRank buggyBaseGraph w' < idRank buggyBaseGraph w := hco.2.2
      have hmax := hc_s.2.2.2 w vw hwc hlt1
      omega
  · intro a; intros; exact False.elim (buggy_no_rmw a (by assumption))
  · intro slice _ id hcycle
    have hstep : ∀ x y, Rel.restrict (Rel.union buggyGraph.po
        (Rel.inter (buggyGraph.toByteGraph.strong buggyGraph.po) buggyGraph.toByteGraph.communication)) slice x y →
        idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
      intro x y ⟨_, edge, _⟩
      rcases edge with hpo | ⟨_, hcomm⟩
      · exact idRank_po_lt hpo
      · rcases hcomm with ⟨b, hrf | hco | ⟨_, hfr⟩⟩
        · exact idRank_rf_lt hrf
        · exact idRank_co_lt hco
        · exact idRank_fr_lt hfr
    have hpath : ∀ x y, Rel.TC (Rel.restrict (Rel.union buggyGraph.po
        (Rel.inter (buggyGraph.toByteGraph.strong buggyGraph.po) buggyGraph.toByteGraph.communication)) slice) x y →
        idRank buggyBaseGraph x < idRank buggyBaseGraph y := by
      intro x y p
      induction p with
      | edge e => exact hstep _ _ e
      | tail _ e ih => exact Nat.lt_trans ih (hstep _ _ e)
    exact Nat.lt_irrefl _ (hpath id id hcycle)
  · intro r w b _ _ hc hrf
    have h1 := idRank_cause_lt b hc
    have h2 := idRank_rf_lt hrf
    omega
  · intro w r b s vw hww _ hc hco hrf
    have h1 := idRank_cause_lt b hc
    cases s with
    | initial =>
      have h2 := hrf.2.2 w vw hww
      omega
    | event w0 =>
      have hco_lt := idRank_co_lt hco
      have hmax := hrf.2.2.2 w vw hww h1
      omega

theorem buggy_candidate_constraints : CandidateConstraints buggyObserved buggyWitness := by
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _ buggy_no_placementRead
      faultFree := ExecutionCandidate.complete_faultFree _ buggy_complete
      ownership := fun id ev he => (buggy_all_events_form id ev he).1
      programPoints := buggy_programPoints
      asyncIdentities := ?_
      asyncSlots := ?_
      readsFromEndpoints := fun b s r hr => ⟨hr.1, hr.2.1⟩
      coherenceEndpoints := fun b s t hc => ⟨hc.1, by rcases hc.2.1 with ⟨w, v, rfl, hw⟩; exact ⟨v, hw⟩⟩
      scStructure := ?_
      proxyFenceForms := fun id _ _ h => by change buggyGraph.proxyFence? id = some _ at h; rw [buggy_no_proxyFence] at h; cases h
      fullBarrierArrivals := fun a p use ha => by
        rcases buggy_barrierArrival_cases a p use ha with ⟨_, _, rfl, _⟩; simp [BarrierUse.validCount]
      fullBarrierReturns := fun ret p use hr => by
        rcases buggy_barrierReturn_cases ret p use hr with ⟨_, _, rfl, _⟩; simp [BarrierUse.validCount]
      barriers := buggy_barrier_protocol
      mbarriers := ?_
      mbarrierSerialization := fun _ _ _ _ _ h _ _ => by
        simp [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching, buggyWitness] at h
      bulkCompletion := ?_
      copyMBarrierCompletion := ?_
      shuffles := buggy_shuffle_protocol
      mma := ?_
      ldMatrix := ?_
      wgmma := ?_
      memory := buggy_memory_laws }
  · refine ⟨(fun id _ _ hi => by change buggyGraph.asyncIssue? id = some _ at hi; rw [buggy_no_asyncIssue] at hi; cases hi),
      (fun a b _ _ _ _ ha => by change buggyGraph.asyncIssue? a = some _ at ha; rw [buggy_no_asyncIssue] at ha; cases ha),
      (fun id ev identity he ho => by
        cases h : ev.origin <;> simp [EventOrigin.asyncIdentity?, h] at ho
        exact False.elim (buggy_no_asyncOrigin id ev he _ _ _ _ h))⟩
  · intro x y _ _ _ _ _ _ hx _ hox
    exact False.elim (buggy_no_asyncOrigin x _ hx _ _ _ _ hox)
  · refine ⟨(fun id h => (show ∀ x y, (buggyWitness.graph (.single buggyObserved)).sc.TC x y → False from
        fun x y p => by induction p with | edge e => exact e | tail _ e _ => exact e) id id h),
      (fun x y h => False.elim h),
      (fun x y _ hx => False.elim (buggy_no_sc x hx))⟩
  · refine ⟨(fun _ => by simp [ExecutionGraph.emptyMBarrierMatching, buggyWitness]),
      (fun id _ hm => by change buggyGraph.mbarrier? id = some _ at hm; rw [buggy_no_mbarrier] at hm; cases hm),
      (by intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching, buggyWitness]),
      (fun _ => rfl),
      (by intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching, buggyWitness]),
      (by intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching, buggyWitness]),
      (by intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching, buggyWitness]),
      (by intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching, buggyWitness])⟩
  · refine ⟨(fun _ _ _ _ _ hi => by change buggyGraph.asyncIssue? _ = some _ at hi; rw [buggy_no_asyncIssue] at hi; cases hi),
      (fun _ _ _ h => by rcases h with ⟨_, _, _, _, _, _, _, _, hm, _⟩; change buggyGraph.mbarrier? _ = some _ at hm; rw [buggy_no_mbarrier] at hm; cases hm),
      (fun id ev _ _ he _ hk => by have hf := buggy_all_events_form id ev he; simp [BuggyEventForm, hk] at hf)⟩
  · refine ⟨(fun _ _ _ _ _ hi => by change buggyGraph.asyncIssue? _ = some _ at hi; rw [buggy_no_asyncIssue] at hi; cases hi),
      (fun _ _ _ h => by
        rcases h with ⟨_, _, _, _, _, _, _, _, hm, _⟩
        change buggyGraph.mbarrier? _ = some _ at hm
        rw [buggy_no_mbarrier] at hm; cases hm),
      (fun _ _ _ _ hi => by change buggyGraph.asyncIssue? _ = some _ at hi; rw [buggy_no_asyncIssue] at hi; cases hi),
      (fun _ _ _ h => by
        rcases h with ⟨_, _, _, event, _, _, _, _, he, _, _, _, hk, _⟩
        have hf := buggy_all_events_form _ event he
        simp [BuggyEventForm, hk] at hf),
      (fun _ _ _ h => by
        rcases h with ⟨_, _, _, event, _, _, _, _, he, _, _, _, hk, _⟩
        have hf := buggy_all_events_form _ event he
        simp [BuggyEventForm, hk] at hf),
      (fun id ev _ _ _ _ _ _ he _ hk => by
        have hf := buggy_all_events_form id ev he
        simp [BuggyEventForm, hk] at hf),
      (fun id _ _ hm => by change buggyGraph.mbarrier? id = some _ at hm; rw [buggy_no_mbarrier] at hm; cases hm)⟩
  · refine ⟨(fun id _ _ hm => by change buggyGraph.mma16816? id = some _ at hm; rw [buggy_no_mma] at hm; cases hm),
      (fun id _ _ hm => by change buggyGraph.mma16816? id = some _ at hm; rw [buggy_no_mma] at hm; cases hm),
      (fun a _ _ _ _ _ ha => by change buggyGraph.mma16816? a = some _ at ha; rw [buggy_no_mma] at ha; cases ha),
      (fun a _ _ _ _ _ ha => by change buggyGraph.mma16816? a = some _ at ha; rw [buggy_no_mma] at ha; cases ha),
      (fun id _ _ _ ha => by change buggyGraph.mma16816? id = some _ at ha; rw [buggy_no_mma] at ha; cases ha)⟩
  · refine ⟨(fun id _ _ hl => by change buggyGraph.ldMatrix? id = some _ at hl; rw [buggy_no_ldMatrix] at hl; cases hl),
      (fun id _ _ hl => by change buggyGraph.ldMatrix? id = some _ at hl; rw [buggy_no_ldMatrix] at hl; cases hl),
      (fun id _ _ hl => by change buggyGraph.ldMatrix? id = some _ at hl; rw [buggy_no_ldMatrix] at hl; cases hl),
      (fun a _ _ _ _ _ ha => by change buggyGraph.ldMatrix? a = some _ at ha; rw [buggy_no_ldMatrix] at ha; cases ha),
      (fun a _ _ _ _ _ ha => by change buggyGraph.ldMatrix? a = some _ at ha; rw [buggy_no_ldMatrix] at ha; cases ha),
      (fun id _ _ _ ha => by change buggyGraph.ldMatrix? id = some _ at ha; rw [buggy_no_ldMatrix] at ha; cases ha)⟩
  · refine ⟨⟨(fun id _ _ _ hw => by change buggyGraph.wgmmaIssue? id = some _ at hw; rw [buggy_no_wgmmaIssue] at hw; cases hw),
      (fun id _ _ _ hw => by change buggyGraph.wgmmaIssue? id = some _ at hw; rw [buggy_no_wgmmaIssue] at hw; cases hw),
      (fun a _ _ _ _ _ _ _ ha => by change buggyGraph.wgmmaIssue? a = some _ at ha; rw [buggy_no_wgmmaIssue] at ha; cases ha),
      (fun a _ _ _ _ _ _ _ ha => by change buggyGraph.wgmmaIssue? a = some _ at ha; rw [buggy_no_wgmmaIssue] at ha; cases ha),
      (fun id _ _ _ hw => by change buggyGraph.wgmmaIssue? id = some _ at hw; rw [buggy_no_wgmmaIssue] at hw; cases hw),
      (fun id _ _ _ _ _ hw => by change buggyGraph.wgmmaIssue? id = some _ at hw; rw [buggy_no_wgmmaIssue] at hw; cases hw),
      (fun id _ _ _ hw => by change buggyGraph.wgmmaIssue? id = some _ at hw; rw [buggy_no_wgmmaIssue] at hw; cases hw)⟩,
      ⟨(fun id _ _ hw => by change buggyGraph.wgmmaControl? id = some _ at hw; rw [buggy_no_wgmmaControl] at hw; cases hw),
      (fun a _ _ _ _ _ ha => by change buggyGraph.wgmmaControl? a = some _ at ha; rw [buggy_no_wgmmaControl] at ha; cases ha),
      (fun a _ _ _ _ _ ha => by change buggyGraph.wgmmaControl? a = some _ at ha; rw [buggy_no_wgmmaControl] at ha; cases ha)⟩,
      (fun _ _ _ _ _ hw => by change buggyGraph.wgmmaIssue? _ = some _ at hw; rw [buggy_no_wgmmaIssue] at hw; cases hw)⟩

-- ============================================================================
-- 8. Counterexample Theorem
-- ============================================================================

theorem buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ) (profile : MachineProfile),
      Pre p initial a0 a1 ∧
      ∃ e : ObservedExecution (buggyKernel p profile initial),
        Consistent e ∧ e.execution.Complete ∧ ¬ Post a0 a1 e.observed := by
  refine ⟨demoParams, counterInitial, counterA0, counterA1, defaultProfile, counter_pre,
    buggyObserved, ⟨buggy_admitted demoParams defaultProfile counterInitial,
      ⟨buggyWitness, buggy_candidate_constraints⟩⟩, buggy_complete, ?_⟩
  intro hpost
  have hsum : ctaSum counterA0 = 0 := by
    simp [ctaSum, counterA0]
  have hbytes : ∀ i : Fin FloatFormat.f32.bytes, realBytes .f32 32 i = realBytes .f32 0 i := by
    intro i
    have hi := hpost.1 ⟨0, by decide⟩ i
    have h4 : FloatFormat.f32.bytes = 4 := rfl
    have hilt4 : i.val < 4 := h4 ▸ i.isLt
    have hlt : i.val < 256 := Nat.lt_trans hilt4 (by decide)
    have hidiv : i.val / 4 = 0 := Nat.div_eq_of_lt hilt4
    have himod : i.val % 4 = i.val := Nat.mod_eq_of_lt hilt4
    have hobs_i : buggyObserved.observed ⟨2, i.val⟩ = realBytes .f32 32 i := by
      change counterObserved ⟨2, i.val⟩ = realBytes .f32 32 i
      simp [counterObserved, hlt, hidiv]
      exact congrArg (realBytes .f32 32) (Fin.ext himod : (⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin FloatFormat.f32.bytes) = i)
    rw [← hobs_i]
    simpa [hsum] using hi
  have heq : (32 : ℝ) = 0 :=
    represented_real_unique .f32 (realBytes .f32 32) 32 0 (realBytes_represents .f32 32) hbytes
  norm_num at heq

#print axioms buggy_counterexample

end Cutlass.Bug0007CtaReduce
