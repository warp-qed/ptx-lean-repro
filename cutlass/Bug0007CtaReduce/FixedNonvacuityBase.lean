import Common.Proof.Relations.CausalityAbsenceRules
import cutlass.Bug0007CtaReduce.FixedForwardTraceProof
import cutlass.Bug0007CtaReduce.SourceProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 400000
set_option maxRecDepth 32768

-- ============================================================================
-- 1. Concrete witness state, ranking, and graph definitions
-- ============================================================================

noncomputable def fixedObservedMem (initial : InitialMemory) (a0 a1 : Tid → ℝ) : InitialMemory :=
  fun byte =>
    if byte.allocation = 2 then
      if byte.offset < 256 then
        realBytes .f32 (ctaSum a0) ⟨byte.offset % 4, Nat.mod_lt _ (by decide)⟩
      else initial byte
    else if byte.allocation = 3 then
      if byte.offset < 256 then
        realBytes .f32 (ctaSum a1) ⟨byte.offset % 4, Nat.mod_lt _ (by decide)⟩
      else initial byte
    else initial byte

noncomputable def fixedObserved (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    ObservedExecution (fixedKernel p profile initial) :=
  ⟨fixedCandidate p profile initial a0 a1,
    observationDomain p hpre.noWrap hpre.disjoint,
    fixedObservedMem initial a0 a1⟩

def fEmptyRf : PhysicalByte → WriteSource → Nat → Prop := fun _ _ _ => False
def fEmptyCo : PhysicalByte → WriteSource → WriteSource → Prop := fun _ _ _ => False
def fEmptySc : Rel Nat := fun _ _ => False

noncomputable def fixedBaseGraph (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (fixedObserved p initial a0 a1 hpre profile).toGraph fEmptyRf fEmptyCo fEmptySc

def fPointLeader (pt : ProgramPoint) : Bool :=
  decide (pt.thread.lane.val = 0)

def fIsArriveKind : EventKind SymbolicByte → Bool
  | .barrierArrive _ => true
  | _ => false

/-- Phase-aware total order rank on fixed-kernel events.
Spaced cleanly so that leader `bar2` (`93`) / non-leader `bar3` (`93`),
leader `st.shared` (`91`) / non-leader `shfl.idx` (`91`), and
non-leader `st.global out0` (`57`) / leader `bar1` (`57`) never collide. -/
def fixedEvRank (ev : Event SymbolicByte) : Nat :=
  match ev.origin with
  | .boundary _ =>
    match ev.kind with
    | .boundary .kernelStart => 0
    | .boundary .kernelEnd => 2000
    | _ => 2050
  | .observer _ _ => 2100
  | .asynchronous _ _ _ _ => 2200
  | .program pt =>
    let leader := fPointLeader pt
    let b0 := if leader then 49 else 44
    let b1 := if leader then 57 else 52
    let b2 := if leader then 93 else 83
    let b3 := if leader then 103 else 93
    if pt.instruction < b0 then 100 + pt.instruction
    else if pt.instruction = b0 then if fIsArriveKind ev.kind then 300 else 400
    else if pt.instruction < b1 then 500 + pt.instruction
    else if pt.instruction = b1 then if fIsArriveKind ev.kind then 700 else 800
    else if pt.instruction < b2 then 900 + pt.instruction
    else if pt.instruction = b2 then if fIsArriveKind ev.kind then 1100 else 1200
    else if pt.instruction < b3 then 1300 + pt.instruction
    else if pt.instruction = b3 then if fIsArriveKind ev.kind then 1500 else 1600
    else 1700 + pt.instruction

def fIdRank (g : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match g.event? id with
  | some ev => fixedEvRank ev
  | none => 3000

def fixedBarrierGen (g : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match g.event? id with
  | some ⟨.program pt, _⟩ =>
    let leader := fPointLeader pt
    let b0 := if leader then 49 else 44
    let b1 := if leader then 57 else 52
    let b2 := if leader then 93 else 83
    if pt.instruction = b0 then 0
    else if pt.instruction = b1 then 1
    else if pt.instruction = b2 then 2
    else 3
  | _ => 3

def fixedShuffleGen (g : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match g.event? id with
  | some ⟨.program pt, _⟩ =>
    let leader := fPointLeader pt
    if pt.instruction = 15 then 0
    else if pt.instruction = 20 then 1
    else if pt.instruction = 25 then 2
    else if pt.instruction = 30 then 3
    else if pt.instruction = 35 then 4
    else if pt.instruction = (if leader then 55 else 50) then 5
    else if pt.instruction = (if leader then 67 else 62) then 6
    else if pt.instruction = (if leader then 71 else 66) then 7
    else if pt.instruction = (if leader then 75 else 70) then 8
    else if pt.instruction = (if leader then 79 else 74) then 9
    else if pt.instruction = (if leader then 83 else 78) then 10
    else 11
  | _ => 11

def fRankedCo (base : ExecutionGraph SymbolicByte) :
    PhysicalByte → WriteSource → WriteSource → Prop
  | byte, s1, s2 =>
    ∃ (v1 v2 : SymbolicByte),
      base.toByteGraph.sourceValue byte s1 v1 ∧
      base.toByteGraph.sourceValue byte s2 v2 ∧
      match s1, s2 with
      | .initial, .event _ => True
      | .event w1, .event w2 => fIdRank base w1 < fIdRank base w2
      | _, _ => False

noncomputable def fRankedRf (base : ExecutionGraph SymbolicByte) :
    PhysicalByte → WriteSource → Nat → Prop
  | byte, s, r =>
    (∃ vr, base.toByteGraph.reads r byte vr) ∧
    (∃ vs, base.toByteGraph.sourceValue byte s vs) ∧
    match s with
    | .initial =>
      ∀ w vw, base.toByteGraph.writes w byte vw → fIdRank base r < fIdRank base w
    | .event w =>
      fIdRank base w < fIdRank base r ∧
      ∀ w' vw', base.toByteGraph.writes w' byte vw' → fIdRank base w' < fIdRank base r →
        fIdRank base w' ≤ fIdRank base w

noncomputable def fixedWitness (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) : ConsistencyWitness :=
  let base := fixedBaseGraph p initial a0 a1 hpre profile
  { rf := fRankedRf base
    co := fRankedCo base
    sc := fEmptySc
    barriers := ⟨fixedBarrierGen base⟩
    mbarriers := ⟨fun _ => [], fun _ _ => MBarrierLife.initial, fun _ => 0⟩
    shuffles := ⟨fixedShuffleGen base⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

noncomputable def fixedGraph (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) : ExecutionGraph SymbolicByte :=
  (fixedWitness p initial a0 a1 hpre profile).graph (fixedObserved p initial a0 a1 hpre profile)

-- ============================================================================
-- 2. Explicit event list and classification
-- ============================================================================

noncomputable def fixedThreadEventList (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (t : Tid) : List (Event SymbolicByte) :=
  let L := isWarpLeaderF t
  let b0 := if L then 49 else 44
  let b1 := if L then 57 else 52
  let b2 := if L then 93 else 83
  let b3 := if L then 103 else 93
  let fd := fixedForwardData p noWrap a0 a1 t
  let w := tidWarp t
  let l := tidLane t
  [ fStartEvent t
  , fMemLoadEvent t 1 (fixedParamAccess p 0)
  , fMemLoadEvent t 2 (fixedParamAccess p 1)
  , fMemLoadEvent t 3 (fixedParamAccess p 2)
  , fMemLoadEvent t 4 (fixedParamAccess p 3)
  , fMemLoadEvent t 10 (fixedGlobalAccess p .in0 t (noWrap .in0) (a0 t))
  , fShflBflyEvent t 15 16 (fStage0 a0 w l) fd.b0s
  , fShflBflyEvent t 20 8 (fStage1 a0 w l) fd.b1s
  , fShflBflyEvent t 25 4 (fStage2 a0 w l) fd.b2s
  , fShflBflyEvent t 30 2 (fStage3 a0 w l) fd.b3s
  , fShflBflyEvent t 35 1 (fStage4 a0 w l) fd.b4s ] ++
  (if L then
    [fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (fStage5 a0 w l))]
   else []) ++
  [ fBarArriveEvent t b0
  , fBarReturnEvent t b0
  , fMemLoadEvent t (b0 + 1) (fixedSharedAccess 4 (by decide) fd.s0_1)
  , fMemLoadEvent t (b0 + 2) (fixedSharedAccess 0 (by decide) fd.s0_0)
  , fShflIdxEvent t (b0 + 6) (if L then fd.s0_0 + fd.s0_1 else fd.s0_0) fd.sh0_outS
  , fBarArriveEvent t b1
  , fBarReturnEvent t b1
  , fMemStoreEvent t (b1 + 5) (fixedGlobalAccess p .out0 t (noWrap .out0) fd.sh0_out)
  , fMemLoadEvent t (b1 + 8) (fixedGlobalAccess p .in1 t (noWrap .in1) (a1 t))
  , fShflBflyEvent t (b1 + 10) 16 (fStage0 a1 w l) fd.c0s
  , fShflBflyEvent t (b1 + 14) 8 (fStage1 a1 w l) fd.c1s
  , fShflBflyEvent t (b1 + 18) 4 (fStage2 a1 w l) fd.c2s
  , fShflBflyEvent t (b1 + 22) 2 (fStage3 a1 w l) fd.c3s
  , fShflBflyEvent t (b1 + 26) 1 (fStage4 a1 w l) fd.c4s ] ++
  (if L then
    [fMemStoreEvent t 91 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (fStage5 a1 w l))]
   else []) ++
  [ fBarArriveEvent t b2
  , fBarReturnEvent t b2
  , fMemLoadEvent t (b2 + 1) (fixedSharedAccess 4 (by decide) fd.s1_1)
  , fMemLoadEvent t (b2 + 2) (fixedSharedAccess 0 (by decide) fd.s1_0)
  , fShflIdxEvent t (b2 + 8) (if L then fd.s1_0 + fd.s1_1 else fd.s1_0) fd.sh1_outS
  , fBarArriveEvent t b3
  , fBarReturnEvent t b3
  , fMemStoreEvent t (b3 + 4) (fixedGlobalAccess p .out1 t (noWrap .out1) fd.sh1_out)
  , fExitEvent t (b3 + 5) ]

theorem fixedThreadEvents_eq_list (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (t : Tid) :
    (fixedForwardData p noWrap a0 a1 t).threadEvents = fixedThreadEventList p noWrap a0 a1 t := by
  by_cases hl : isWarpLeaderF t = true
  all_goals
    simp [FixedThreadData.threadEvents, fixedForwardData, fixedThreadEventList,
      FixedThreadData.warpSum0, FixedThreadData.warpSum1,
      fStage5, fStage4, fStage3, fStage2, fStage1, fStage0, warpTid_tid, hl]

theorem fnv_coord_mem (t : Tid) : coord t ∈ geometry.threadCoords :=
  List.mem_flatMap.mpr
    ⟨(coord t).block, Coord3.mem_enumerate _, List.mem_map.mpr ⟨(coord t).localThread, Coord3.mem_enumerate _, rfl⟩⟩

def fnv_localX (c : ThreadCoord geometry) : Tid :=
  ⟨c.localThread.x.val, c.localThread.x.isLt⟩

theorem fnv_coord_tid (c : ThreadCoord geometry) :
    c = coord (fnv_localX c) := by
  rcases c with ⟨⟨bx, by_, bz⟩, ⟨lx, ly, lz⟩⟩
  have hbx : bx.val = 0 := by have := bx.isLt; simp [geometry] at this; omega
  have hby : by_.val = 0 := by have := by_.isLt; simp [geometry] at this; omega
  have hbz : bz.val = 0 := by have := bz.isLt; simp [geometry] at this; omega
  have hly : ly.val = 0 := by have := ly.isLt; simp [geometry] at this; omega
  have hlz : lz.val = 0 := by have := lz.isLt; simp [geometry] at this; omega
  dsimp only [fnv_localX, coord]
  congr 1
  · rw [Coord3.mk.injEq]
    exact ⟨Fin.ext (by simp [hbx]), Fin.ext (by simp [hby]), Fin.ext (by simp [hbz])⟩
  · congr 1 <;> apply Fin.ext <;> simp [hly, hlz]

theorem fnv_thread_cta (t : Tid) : (thread t).cta = cta0 := by
  simp [thread, LaunchGeometry.threadId, geometry, cta0, LaunchGeometry.clusterRank, Coord3.linear, coord]

theorem fixedObserved_events_mem {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (ev : Event SymbolicByte) :
    ev ∈ (fixedObserved p initial a0 a1 hpre profile).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      (∃ t : Tid, ev ∈ fixedThreadEventList p hpre.noWrap a0 a1 t) ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ (fixedObserved p initial a0 a1 hpre profile).observerEvents := by
  simp only [ObservedExecution.events, ExecutionCandidate.events, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, fixedObserved]
  constructor
  · rintro (((h | ⟨th, _, hmem⟩) | h) | h)
    · exact Or.inl h
    · let th' : ThreadCoord geometry := th
      let t : Tid := fnv_localX th'
      have hth_eq : th' = coord t := fnv_coord_tid th'
      change ev ∈ (fixedCandidate p profile initial a0 a1).threadEvents th' at hmem
      rw [hth_eq, fixed_threadEvents_eq (hpre := hpre), fixedThreadEvents_eq_list] at hmem
      exact Or.inr (Or.inl ⟨t, hmem⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | ⟨t, hmem⟩ | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · refine Or.inl (Or.inl (Or.inr ⟨coord t, fnv_coord_mem t, ?_⟩))
      change ev ∈ (fixedCandidate p profile initial a0 a1).threadEvents (coord t)
      rw [fixed_threadEvents_eq (hpre := hpre), fixedThreadEvents_eq_list]
      exact hmem
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem fnv_event_of_thread_mem {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (t : Tid) (ev : Event SymbolicByte)
    (h : ev ∈ fixedThreadEventList p hpre.noWrap a0 a1 t) :
    ∃ id, (fixedGraph p initial a0 a1 hpre profile).event? id = some ev := by
  have hmem : ev ∈ (fixedObserved p initial a0 a1 hpre profile).events :=
    (fixedObserved_events_mem ev).mpr (Or.inr (Or.inl ⟨t, h⟩))
  obtain ⟨id, hid⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨id, hid⟩

def FixedEventForm (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (ev : Event SymbolicByte) : Prop :=
  (match ev.origin with
   | .program pt => pt.thread.cta = cta0
   | .asynchronous _ _ _ _ => False
   | _ => True) ∧
  (match ev.kind with
   | .memory op =>
     (op.kind = .load ∨ op.kind = .store) ∧
     (op.attributes = ⟨.weak, none, .generic⟩ ∨ op.attributes = ⟨.relaxed, some .sys, .generic⟩) ∧
     (match op.read, op.write with
      | some acc, none => op.kind = .load ∧ acc.footprint.space = .global 0 ∨
                          op.kind = .load ∧ acc.footprint.space = .kernelParam 0 0 ∨
                          op.kind = .load ∧ acc.footprint.space = .shared cta0
      | none, some acc => op.kind = .store ∧ acc.footprint.space = .global 0 ∨
                          op.kind = .store ∧ acc.footprint.space = .shared cta0
      | _, _ => False)
   | .barrierArrive use => use = ⟨1, some 64, true⟩
   | .barrierReturn use => use = ⟨1, some 64, true⟩
   | .shuffle _ => True
   | .boundary _ => True
   | .threadStart => True
   | .threadExit => True
   | _ => False) ∧
  (match ev.origin, ev.kind with
   | .program pt, _ => ∃ t : Tid, pt.thread = thread t ∧ ev ∈ fixedThreadEventList p noWrap a0 a1 t
   | .boundary _, .boundary .kernelStart => True
   | .boundary _, .boundary .kernelEnd => True
   | .observer _ _, .memory op => op.kind = .load ∧ op.attributes = ⟨.relaxed, some .sys, .generic⟩ ∧ op.write = none ∧
       ∃ acc, op.read = some acc ∧ acc.footprint.space = .global 0
   | _, _ => False)

theorem fixed_all_events_form {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (id : Nat) (ev : Event SymbolicByte)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some ev) :
    FixedEventForm p hpre.noWrap a0 a1 ev := by
  have hmem := (fixedObserved_events_mem ev).mp (List.mem_of_getElem? he)
  rcases hmem with rfl | ⟨t, ht⟩ | rfl | hobs
  · simp [FixedEventForm]
  · have ht' := ht
    simp only [fixedThreadEventList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hst0) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | hst1) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    all_goals
      try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst0 <;> subst hst0)
      try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst1 <;> subst hst1)
      refine ⟨fnv_thread_cta t, ?_, ⟨t, rfl, ht'⟩⟩
      simp [FixedEventForm, fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent,
        fixedParamAccess, fixedGlobalAccess, fixedSharedAccess, parameterAccess, cta0]
  · simp [FixedEventForm]
  · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
    rcases hobs with ⟨site, hs, rfl⟩
    have hsp : site.address.space = .global 0 := by
      simp only [fixedObserved, observationDomain, observationSites, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and] at hs
      rcases hs with ⟨b, o, rfl⟩
      rfl
    simp [FixedEventForm, observerEvent, singletonFootprint, hsp]

-- ============================================================================
-- 3. Absent protocols & graph properties
-- ============================================================================

section AbsentProtocols
variable {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile}

theorem fixed_no_mbarrier (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).mbarrier? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.mbarrier?, he]
  | some ev =>
    have hf := fixed_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [FixedEventForm, ExecutionGraph.mbarrier?]

theorem fixed_no_asyncWait (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).asyncWait? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.asyncWait?, he]
  | some ev =>
    have hf := fixed_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [FixedEventForm, ExecutionGraph.asyncWait?]

theorem fixed_no_proxyFence (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).proxyFence? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.proxyFence?, he]
  | some ev =>
    have hf := fixed_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [FixedEventForm, ExecutionGraph.proxyFence?]

theorem fixed_no_placementRead (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).placementRead? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.placementRead?, he]
  | some ev =>
    have hf := fixed_all_events_form id ev he
    rcases ev with ⟨orig, kind⟩
    cases orig <;> cases kind <;> simp_all [FixedEventForm, ExecutionGraph.placementRead?]

theorem fixed_no_release (id : Nat) (ev : Event SymbolicByte)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some ev) :
    ev.hasRelease = false := by
  have hk := (fixed_all_events_form id ev he).2.1
  cases hk_eq : ev.kind with
  | memory m =>
    simp only [hk_eq] at hk
    rcases hk.2.1 with h | h <;> simp [Event.hasRelease, hk_eq, h]
  | _ => simp_all [Event.hasRelease]

theorem fixed_no_acquire (id : Nat) (ev : Event SymbolicByte)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some ev) :
    ev.hasAcquire = false := by
  have hk := (fixed_all_events_form id ev he).2.1
  cases hk_eq : ev.kind with
  | memory m =>
    simp only [hk_eq] at hk
    rcases hk.2.1 with h | h <;> simp [Event.hasAcquire, hk_eq, h]
  | _ => simp_all [Event.hasAcquire]

theorem fixed_no_sc (id : Nat) : ¬(fixedGraph p initial a0 a1 hpre profile).isSC id := by
  rintro ⟨ev, he, fsc⟩
  have hf := fixed_all_events_form id ev he
  rcases fsc with ⟨s, hs⟩
  have hk := hf.2.1
  rw [hs] at hk
  exact hk

theorem fixed_no_rmw (id : Nat) : ¬(fixedGraph p initial a0 a1 hpre profile).toByteGraph.rmw id := by
  rintro ⟨m, hm, hrmw⟩
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hm
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [he] at hm
  | some ev =>
    simp only [he, Option.bind_some] at hm
    have hf := fixed_all_events_form id ev he
    have hk := hf.2.1
    cases hkind : ev.kind with
    | memory op =>
      simp only [hkind, Event.memory?, Option.some.injEq] at hm hk
      subst op
      rcases hk.1 with h | h <;> simp [MemoryOperation.isRMW, h] at hrmw
    | _ => simp [hkind, Event.memory?] at hm

theorem fixed_no_asyncOrigin (id : Nat) (ev : Event SymbolicByte)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some ev) :
    ∀ t inst ag sl, ev.origin ≠ .asynchronous t inst ag sl := by
  intro t inst ag sl h
  have hf := fixed_all_events_form id ev he
  have ho := hf.1
  rw [h] at ho
  exact ho

theorem fixed_no_proxyKind (id : Nat) (ev : Event SymbolicByte)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some ev) (f : ProxyFence) :
    ev.kind ≠ .proxyFence f := by
  intro h
  have hf := fixed_all_events_form id ev he
  have hk := hf.2.1
  rw [h] at hk
  exact hk

theorem fixed_no_asyncIssue (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).asyncIssue? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.asyncIssue?, he]
  | some ev =>
    have hk := (fixed_all_events_form id ev he).2.1
    cases hk_eq : ev.kind <;> simp_all [ExecutionGraph.asyncIssue?]

theorem fixed_no_asyncOriginId (id : Nat) (ev : Event SymbolicByte)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some ev) :
    ev.origin.asyncIdentity? = none := by
  have ho := (fixed_all_events_form id ev he).1
  cases horig : ev.origin with
  | asynchronous t i a s => simp [horig] at ho
  | _ => rfl

theorem fixed_no_mma16816 (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).mma16816? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.mma16816?, he]
  | some ev =>
    have hk := (fixed_all_events_form id ev he).2.1
    cases hk_eq : ev.kind <;> simp_all [ExecutionGraph.mma16816?]

theorem fixed_no_ldMatrix (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).ldMatrix? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.ldMatrix?, he]
  | some ev =>
    have hk := (fixed_all_events_form id ev he).2.1
    cases hk_eq : ev.kind <;> simp_all [ExecutionGraph.ldMatrix?]

theorem fixed_no_wgmmaIssue (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).wgmmaIssue? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?, he]
  | some ev =>
    have hk := (fixed_all_events_form id ev he).2.1
    cases hk_eq : ev.kind <;> simp_all [ExecutionGraph.wgmmaIssue?]

theorem fixed_no_wgmmaControl (id : Nat) :
    (fixedGraph p initial a0 a1 hpre profile).wgmmaControl? id = none := by
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [ExecutionGraph.wgmmaControl?, he]
  | some ev =>
    have hk := (fixed_all_events_form id ev he).2.1
    cases hk_eq : ev.kind <;> simp_all [ExecutionGraph.wgmmaControl?]

theorem fixed_scStructure :
    (fixedGraph p initial a0 a1 hpre profile).SCStructure := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact Rel.tc_of_transitive (fun {_ _ _} h => False.elim h) hx
  · intro x y h; cases h
  · intro x' y _ hx _ _; exact False.elim (fixed_no_sc x' hx)

theorem fixed_ownership :
    (fixedGraph p initial a0 a1 hpre profile).eventOwnership := by
  intro id ev he m hm
  have hmem := (fixedObserved_events_mem ev).mp (List.mem_of_getElem? he)
  rcases hmem with rfl | ⟨t, ht⟩ | rfl | hobs
  · simp [Event.memory?] at hm
  · simp only [fixedThreadEventList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hst0) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | hst1) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
    all_goals
      try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst0 <;> subst hst0)
      try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst1 <;> subst hst1)
      simp [Event.memory?, fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent] at hm
      try (subst m; rfl)
  · simp [Event.memory?] at hm
  · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
    rcases hobs with ⟨site, _, rfl⟩
    simp [observerEvent, Event.memory?] at hm
    subst m; rfl

theorem fixed_asyncIdentities :
    (fixedGraph p initial a0 a1 hpre profile).AsyncIdentityRules := by
  constructor
  · intros; simp_all [fixed_no_asyncIssue]
  · intros; simp_all [fixed_no_asyncIssue]
  · intro id ev identity he hid
    rw [fixed_no_asyncOriginId id ev he] at hid
    cases hid

theorem fixed_uniqueAsyncOrigins :
    (fixedGraph p initial a0 a1 hpre profile).uniqueAsyncOrigins := by
  intro x y first last _ _ _ _ hx _ hfirst _
  have hn := fixed_no_asyncOriginId x first hx
  rw [hfirst] at hn; cases hn

theorem fixed_mbarrierProtocol :
    (fixedGraph p initial a0 a1 hpre profile).MBarrierProtocol
      (fixedWitness p initial a0 a1 hpre profile).mbarriers := by
  constructor <;> intros <;>
    simp_all [ExecutionGraph.mbarrierPosition, fixedWitness, fixed_no_mbarrier]

theorem fixed_bulkCompletion :
    (fixedGraph p initial a0 a1 hpre profile).BulkCompletionProtocol := by
  constructor
  · intros; simp_all [fixed_no_asyncIssue]
  · intros; simp_all [ExecutionGraph.bulkCompleteTxOf, fixed_no_asyncIssue]
  · intro id ev _ _ he horigin _ _
    have hn := fixed_no_asyncOriginId id ev he
    dsimp only [EventOrigin.asyncIdentity?] at horigin hn
    rw [hn] at horigin
    cases horigin

theorem fixed_copyMBarrierCompletion :
    (fixedGraph p initial a0 a1 hpre profile).CopyMBarrierProtocol
      (fixedWitness p initial a0 a1 hpre profile).mbarriers := by
  constructor
  · intros; simp_all [fixed_no_asyncIssue]
  · intros; simp_all [ExecutionGraph.copyMBarrierArrivalOf, fixed_no_asyncIssue]
  · intros; simp_all [fixed_no_asyncIssue]
  · intros; simp_all [ExecutionGraph.copyMBarrierReserveOf, fixed_no_asyncIssue]
  · intros; simp_all [ExecutionGraph.copyMBarrierReserveOf, fixed_no_asyncIssue]
  · intro id ev _ _ _ _ _ _ he horigin _ _
    have hn := fixed_no_asyncOriginId id ev he
    dsimp only [EventOrigin.asyncIdentity?] at horigin hn
    rw [hn] at horigin
    cases horigin
  · intros; simp_all [fixed_no_mbarrier]

theorem fixed_mmaProtocol :
    (fixedGraph p initial a0 a1 hpre profile).Mma16816Protocol geometry
      (fixedWitness p initial a0 a1 hpre profile).mma := by
  constructor <;> intros <;> simp_all [fixed_no_mma16816]

theorem fixed_ldMatrixProtocol :
    (fixedGraph p initial a0 a1 hpre profile).LdMatrixProtocol geometry
      (fixedWitness p initial a0 a1 hpre profile).ldMatrix := by
  constructor <;> intros <;> simp_all [fixed_no_ldMatrix]

theorem fixed_wgmmaProtocol :
    (fixedGraph p initial a0 a1 hpre profile).WgmmaProtocol
      (fixedObserved p initial a0 a1 hpre profile).execution
      (fixedWitness p initial a0 a1 hpre profile).wgmma
      (fixedWitness p initial a0 a1 hpre profile).wgmmaControls
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  constructor
  · constructor <;> intros <;> simp_all [fixed_no_wgmmaIssue]
  · constructor <;> intros <;> simp_all [fixed_no_wgmmaControl]
  · simp [ExecutionGraph.WgmmaResultRule, fixed_no_wgmmaIssue]

end AbsentProtocols


end Cutlass.Bug0007CtaReduce
