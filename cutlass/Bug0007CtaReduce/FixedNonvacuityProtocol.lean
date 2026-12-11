import cutlass.Bug0007CtaReduce.FixedNonvacuityBase

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 400000
set_option maxRecDepth 32768

-- ============================================================================
-- 4. Unique program points, barriers, and shuffles
-- ============================================================================

theorem fixed_programPoint_key_nodup (leader : Bool) :
    (let b0 := if leader then 49 else 44
     let b1 := if leader then 57 else 52
     let b2 := if leader then 93 else 83
     let b3 := if leader then 103 else 93
     ([ (0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (10, 0, 0),
        (15, 0, 0), (20, 0, 0), (25, 0, 0), (30, 0, 0), (35, 0, 0) ] ++
      (if leader then [(45, 0, 0)] else []) ++
      [ (b0, 0, 0), (b0, 1, 1), (b0 + 1, 0, 0), (b0 + 2, 0, 0), (b0 + 6, 0, 0),
        (b1, 0, 0), (b1, 1, 1), (b1 + 5, 0, 0), (b1 + 8, 0, 0),
        (b1 + 10, 0, 0), (b1 + 14, 0, 0), (b1 + 18, 0, 0), (b1 + 22, 0, 0), (b1 + 26, 0, 0) ] ++
      (if leader then [(91, 0, 0)] else []) ++
      [ (b2, 0, 0), (b2, 1, 1), (b2 + 1, 0, 0), (b2 + 2, 0, 0), (b2 + 8, 0, 0),
        (b3, 0, 0), (b3, 1, 1), (b3 + 4, 0, 0), (b3 + 5, 0, 0) ] : List (Nat × Nat × Nat))).Nodup := by
  cases leader <;> decide

theorem fixed_thread_nodup (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (t : Tid) :
    ((fixedThreadEventList p noWrap a0 a1 t).filterMap Event.programPoint).Nodup := by
  have heq : (fixedThreadEventList p noWrap a0 a1 t).filterMap Event.programPoint =
      (let L := isWarpLeaderF t
       let b0 := if L then 49 else 44
       let b1 := if L then 57 else 52
       let b2 := if L then 93 else 83
       let b3 := if L then 103 else 93
       [ (0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (10, 0, 0),
         (15, 0, 0), (20, 0, 0), (25, 0, 0), (30, 0, 0), (35, 0, 0) ] ++
       (if L then [(45, 0, 0)] else []) ++
       [ (b0, 0, 0), (b0, 1, 1), (b0 + 1, 0, 0), (b0 + 2, 0, 0), (b0 + 6, 0, 0),
         (b1, 0, 0), (b1, 1, 1), (b1 + 5, 0, 0), (b1 + 8, 0, 0),
         (b1 + 10, 0, 0), (b1 + 14, 0, 0), (b1 + 18, 0, 0), (b1 + 22, 0, 0), (b1 + 26, 0, 0) ] ++
       (if L then [(91, 0, 0)] else []) ++
       [ (b2, 0, 0), (b2, 1, 1), (b2 + 1, 0, 0), (b2 + 2, 0, 0), (b2 + 8, 0, 0),
         (b3, 0, 0), (b3, 1, 1), (b3 + 4, 0, 0), (b3 + 5, 0, 0) ]).map
       (fun x : Nat × Nat × Nat => ⟨thread t, x.1, x.2.1, x.2.2⟩) := by
    by_cases hl : isWarpLeaderF t = true
    · simp only [fixedThreadEventList, hl, ↓reduceIte,
        fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent,
        List.filterMap_append, List.map_append, List.filterMap_cons, List.filterMap_nil,
        List.map_cons, List.map_nil, Event.programPoint, EventOrigin.programPoint,
        List.cons_append, List.nil_append]
    · have hlf : isWarpLeaderF t = false := Bool.eq_false_iff.mpr hl
      simp only [fixedThreadEventList, hlf, Bool.false_eq_true, ↓reduceIte,
        fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent,
        List.filterMap_append, List.map_append, List.filterMap_cons, List.filterMap_nil,
        List.map_cons, List.map_nil, Event.programPoint, EventOrigin.programPoint,
        List.cons_append, List.nil_append]
  rw [heq]
  apply List.Nodup.map
  · intro x y h
    simp only [ProgramPoint.mk.injEq, true_and] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · exact fixed_programPoint_key_nodup (isWarpLeaderF t)

theorem fixed_thread_programPoint_mem {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {a0 a1 : Tid → ℝ} {t : Tid} {ev : Event SymbolicByte} {pt : ProgramPoint}
    (hev : ev ∈ fixedThreadEventList p noWrap a0 a1 t) (hp : ev.programPoint = some pt) :
    pt.thread = thread t := by
  rcases ev with ⟨orig, kind⟩
  cases orig with
  | program p0 =>
    simp only [Event.programPoint, EventOrigin.programPoint, Option.some.injEq] at hp
    subst hp
    by_cases hl : isWarpLeaderF t = true
    · simp only [fixedThreadEventList, hl, ↓reduceIte,
        fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
        Event.mk.injEq, EventOrigin.program.injEq] at hev
      rcases hev with (((((h|h|h|h|h|h|h|h|h|h|h)|h)|(h|h|h|h|h|h|h|h|h|h|h|h|h|h))|h)|(h|h|h|h|h|h|h|h|h)) <;>
        (rcases h with ⟨rfl, _⟩; rfl)
    · have hlf : isWarpLeaderF t = false := Bool.eq_false_iff.mpr hl
      simp only [fixedThreadEventList, hlf, Bool.false_eq_true, ↓reduceIte,
        fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
        fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or,
        Event.mk.injEq, EventOrigin.program.injEq] at hev
      rcases hev with ((h|h|h|h|h|h|h|h|h|h|h)|(h|h|h|h|h|h|h|h|h|h|h|h|h|h))|(h|h|h|h|h|h|h|h|h) <;>
        (rcases h with ⟨rfl, _⟩; rfl)
  | _ => simp [Event.programPoint, EventOrigin.programPoint] at hp

theorem fPointLeader_thread (t : Tid) (inst slot ph : Nat) :
    fPointLeader ⟨thread t, inst, slot, ph⟩ = isWarpLeaderF t := by
  simp [fPointLeader, thread, LaunchGeometry.threadId, Coord3.linear, geometry, coord, isWarpLeaderF]

theorem fixed_thread_injective {t1 t2 : Tid} (h : thread t1 = thread t2) : t1 = t2 := by
  have hc : coord t1 = coord t2 := geometry.threadId_injective h
  exact congrArg (fun c : ThreadCoord geometry => c.localThread.x) hc

theorem fixed_thread_eq_geometry {th : ThreadId} (hth : th ∈ geometry.threads) :
    ∃ t : Tid, th = thread t := by
  simp only [geometry, LaunchGeometry.threads, List.mem_map] at hth
  obtain ⟨c, _, rfl⟩ := hth
  exact ⟨fnv_localX c, by
    change geometry.threadId c = thread (fnv_localX c)
    conv_lhs => rw [fnv_coord_tid c]
    rfl⟩

theorem fixed_programPoints (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    (fixedGraph p initial a0 a1 hpre profile).uniqueProgramPoints := by
  apply (fixedGraph p initial a0 a1 hpre profile).uniqueProgramPoints_of_filterMap_nodup
  change ((fixedObserved p initial a0 a1 hpre profile).events.filterMap Event.programPoint).Nodup
  have hobsNil : ((fixedObserved p initial a0 a1 hpre profile).observerEvents.filterMap Event.programPoint) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro ev hev
    simp only [ObservedExecution.observerEvents, List.mem_map] at hev
    rcases hev with ⟨_, _, rfl⟩
    rfl
  have hev_eq : ((fixedObserved p initial a0 a1 hpre profile).events.filterMap Event.programPoint) =
      geometry.threadCoords.flatMap
        (fun th => (fixedThreadEventList p hpre.noWrap a0 a1 (fnv_localX th)).filterMap Event.programPoint) := by
    dsimp only [ObservedExecution.events, ExecutionCandidate.events]
    rw [List.filterMap_append, hobsNil, List.append_nil]
    dsimp only [fixedObserved, fixedKernel]
    rw [List.filterMap_append, List.filterMap_append]
    simp only [List.filterMap_cons, List.filterMap_nil, Event.programPoint, EventOrigin.programPoint,
      List.nil_append, List.append_nil]
    rw [List.filterMap_flatMap]
    refine congrArg (List.flatMap · geometry.threadCoords) (funext fun th => ?_)
    have hth : (fixedCandidate p profile initial a0 a1).threadEvents th =
        fixedThreadEventList p hpre.noWrap a0 a1 (fnv_localX th) := by
      conv_lhs => rw [fnv_coord_tid th]
      rw [fixed_threadEvents_eq (hpre := hpre), fixedThreadEvents_eq_list]
    exact congrArg (List.filterMap Event.programPoint) hth
  rw [hev_eq]
  apply List.nodup_flatMap.mpr
  refine ⟨fun th _ => fixed_thread_nodup p hpre.noWrap a0 a1 (fnv_localX th), ?_⟩
  apply geometry.threadCoords_nodup.imp
  intro c1 c2 hne
  apply List.disjoint_left.mpr
  intro pt h1 h2
  obtain ⟨ev1, hev1, hp1⟩ := List.mem_filterMap.mp h1
  obtain ⟨ev2, hev2, hp2⟩ := List.mem_filterMap.mp h2
  have hth1 := fixed_thread_programPoint_mem hev1 hp1
  have hth2 := fixed_thread_programPoint_mem hev2 hp2
  have htid : fnv_localX c1 = fnv_localX c2 := fixed_thread_injective (hth1.symm.trans hth2)
  apply hne
  rw [fnv_coord_tid c1, fnv_coord_tid c2, htid]

def fixedBarInst (t : Tid) (k : Fin 4) : Nat :=
  let L := isWarpLeaderF t
  match k with
  | ⟨0, _⟩ => if L then 49 else 44
  | ⟨1, _⟩ => if L then 57 else 52
  | ⟨2, _⟩ => if L then 93 else 83
  | ⟨3, _⟩ => if L then 103 else 93

theorem fnv_barArrive_mem (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (t : Tid) (k : Fin 4) :
    fBarArriveEvent t (fixedBarInst t k) ∈ fixedThreadEventList p noWrap a0 a1 t := by
  fin_cases k <;> by_cases hl : isWarpLeaderF t = true <;>
    simp [fixedBarInst, hl, fixedThreadEventList]

theorem fixed_barArrive_gen_eq {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} {id : Nat} {t : Tid} {k : Fin 4}
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some (fBarArriveEvent t (fixedBarInst t k))) :
    fixedBarrierGen (fixedBaseGraph p initial a0 a1 hpre profile) id = k.val := by
  simp only [fixedBarrierGen, show (fixedBaseGraph p initial a0 a1 hpre profile).event? id = some _ from he,
    fBarArriveEvent, fPointLeader_thread]
  fin_cases k <;> by_cases hl : isWarpLeaderF t = true <;> simp [fixedBarInst, hl]

theorem fixed_barReturn_gen_eq {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} {id : Nat} {t : Tid} {k : Fin 4}
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id = some (fBarReturnEvent t (fixedBarInst t k))) :
    fixedBarrierGen (fixedBaseGraph p initial a0 a1 hpre profile) id = k.val := by
  simp only [fixedBarrierGen, show (fixedBaseGraph p initial a0 a1 hpre profile).event? id = some _ from he,
    fBarReturnEvent, fPointLeader_thread]
  fin_cases k <;> by_cases hl : isWarpLeaderF t = true <;> simp [fixedBarInst, hl]

theorem fixed_barrierArrival_cases {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (id : Nat) (pt : ProgramPoint) (use : BarrierUse)
    (h : (fixedGraph p initial a0 a1 hpre profile).barrierArrival? id = some (pt, use)) :
    ∃ (t : Tid) (k : Fin 4),
      pt = ⟨thread t, fixedBarInst t k, 0, 0⟩ ∧
      use = ⟨1, some 64, true⟩ ∧
      fixedBarrierGen (fixedBaseGraph p initial a0 a1 hpre profile) id = k.val ∧
      (fixedGraph p initial a0 a1 hpre profile).event? id = some (fBarArriveEvent t (fixedBarInst t k)) := by
  simp only [ExecutionGraph.barrierArrival?] at h
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    have hf := fixed_all_events_form id ev he
    cases hev_eq : ev with
    | mk orig0 kind0 =>
      subst hev_eq
      simp only [Event.barrierArrival?] at h
      cases orig0 with
      | program p0 =>
        cases kind0 with
        | barrierArrive u =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hp, hu⟩
          subst p0; subst u
          simp only [FixedEventForm] at hf
          rcases hf.2.2 with ⟨t, _, hmem⟩
          by_cases hl : isWarpLeaderF t = true <;>
            simp [fixedThreadEventList, hl, fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
              fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent] at hmem
          · rcases hmem with h0 | h0 | h0 | h0
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨0, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨0, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨1, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨1, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨2, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨2, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨3, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨3, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
          · rcases hmem with h0 | h0 | h0 | h0
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨0, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨0, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨1, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨1, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨2, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨2, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨3, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barArrive_gen_eq (t := t) (k := ⟨3, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarArriveEvent, fixedBarInst, hl] using he),
                by simpa [fBarArriveEvent, fixedBarInst, hl, hp', hu'] using he⟩
        | _ => simp at h
      | _ => simp at h

theorem fixed_barrierReturn_cases {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (id : Nat) (pt : ProgramPoint) (use : BarrierUse)
    (h : (fixedGraph p initial a0 a1 hpre profile).barrierReturn? id = some (pt, use)) :
    ∃ (t : Tid) (k : Fin 4),
      pt = ⟨thread t, fixedBarInst t k, 1, 1⟩ ∧
      use = ⟨1, some 64, true⟩ ∧
      fixedBarrierGen (fixedBaseGraph p initial a0 a1 hpre profile) id = k.val ∧
      (fixedGraph p initial a0 a1 hpre profile).event? id = some (fBarReturnEvent t (fixedBarInst t k)) := by
  simp only [ExecutionGraph.barrierReturn?] at h
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    have hf := fixed_all_events_form id ev he
    cases hev_eq : ev with
    | mk orig0 kind0 =>
      subst hev_eq
      simp only [Event.barrierReturn?] at h
      cases orig0 with
      | program p0 =>
        cases kind0 with
        | barrierReturn u =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hp, hu⟩
          subst p0; subst u
          simp only [FixedEventForm] at hf
          rcases hf.2.2 with ⟨t, _, hmem⟩
          by_cases hl : isWarpLeaderF t = true <;>
            simp [fixedThreadEventList, hl, fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
              fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent] at hmem
          · rcases hmem with h0 | h0 | h0 | h0
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨0, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨0, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨1, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨1, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨2, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨2, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨3, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨3, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
          · rcases hmem with h0 | h0 | h0 | h0
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨0, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨0, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨1, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨1, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨2, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨2, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
            · rcases h0 with ⟨hp', hu'⟩
              refine ⟨t, ⟨3, by decide⟩, by rw [hp']; simp [fixedBarInst, hl], hu',
                fixed_barReturn_gen_eq (t := t) (k := ⟨3, by decide⟩) (by rw [hp', hu'] at he; simpa [fBarReturnEvent, fixedBarInst, hl] using he),
                by simpa [fBarReturnEvent, fixedBarInst, hl, hp', hu'] using he⟩
        | _ => simp at h
      | _ => simp at h

theorem fixed_barInst_strictMono (t : Tid) {k1 k2 : Fin 4} (h : k1.val < k2.val) :
    fixedBarInst t k1 < fixedBarInst t k2 := by
  fin_cases k1 <;> fin_cases k2 <;> by_cases hl : isWarpLeaderF t = true <;>
    simp [fixedBarInst, hl] at h ⊢ <;> omega

theorem fixed_barrier_protocol (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    (fixedGraph p initial a0 a1 hpre profile).FullCTABarrierRules geometry
      (fixedWitness p initial a0 a1 hpre profile).barriers := by
  let g := fixedGraph p initial a0 a1 hpre profile
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a pt use ha
    rcases fixed_barrierArrival_cases a pt use ha with ⟨_, _, _, rfl, _, _⟩
    decide
  · intro ret pt use hr
    rcases fixed_barrierReturn_cases ret pt use hr with ⟨t, k, rfl, rfl, hgen, hrev⟩
    obtain ⟨a, haev⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1)
      (hpre := hpre) (profile := profile) t _ (fnv_barArrive_mem p hpre.noWrap a0 a1 t k)
    have ha : g.barrierArrival? a = some (⟨thread t, fixedBarInst t k, 0, 0⟩, ⟨1, some 64, true⟩) := by
      simp [g, ExecutionGraph.barrierArrival?, haev, fBarArriveEvent, Event.barrierArrival?]
    have hga := fixed_barArrive_gen_eq (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) haev
    refine ⟨a, ⟨_, _, ha, rfl, rfl, ?_⟩, ?_⟩
    · change fixedBarrierGen _ a = fixedBarrierGen _ ret; rw [hga, hgen]
    · refine ⟨⟨thread t, fixedBarInst t k, 0, 0⟩, ⟨thread t, fixedBarInst t k, 1, 1⟩, ?_, ?_, rfl, Or.inr ⟨rfl, Nat.zero_lt_one⟩⟩
      · simp [g, ExecutionGraph.programPoint, haev, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint]
      · simp [g, ExecutionGraph.programPoint, hrev, fBarReturnEvent, Event.programPoint, EventOrigin.programPoint]
  · intro a b pt1 pt2 u1 u2 ha hb hth _ hgen
    rcases fixed_barrierArrival_cases a pt1 u1 ha with ⟨ta, ka, rfl, rfl, hga, hea⟩
    rcases fixed_barrierArrival_cases b pt2 u2 hb with ⟨tb, kb, rfl, rfl, hgb, heb⟩
    have ht : ta = tb := fixed_thread_injective hth
    subst tb
    have hkeq : ka = kb := Fin.ext (by
      change fixedBarrierGen _ a = fixedBarrierGen _ b at hgen
      rw [hga, hgb] at hgen; exact hgen)
    subst kb
    exact fixed_programPoints p initial a0 a1 hpre profile a b ⟨thread ta, fixedBarInst ta ka, 0, 0⟩
      (by simp [g, ExecutionGraph.programPoint, hea, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [g, ExecutionGraph.programPoint, heb, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
  · intro a b pt1 pt2 u1 u2 ha hb hth _ hpo
    rcases fixed_barrierArrival_cases a pt1 u1 ha with ⟨ta, ka, rfl, _, hga, hea⟩
    rcases fixed_barrierArrival_cases b pt2 u2 hb with ⟨tb, kb, rfl, _, hgb, heb⟩
    have ht : ta = tb := fixed_thread_injective hth
    subst tb
    obtain ⟨pa, pb, hpa, hpb, hbef⟩ := hpo
    have hpa' : ExecutionGraph.programPoint g a = some ⟨thread ta, fixedBarInst ta ka, 0, 0⟩ := by
      simp [g, ExecutionGraph.programPoint, hea, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint]
    have hpb' : ExecutionGraph.programPoint g b = some ⟨thread ta, fixedBarInst ta kb, 0, 0⟩ := by
      simp [g, ExecutionGraph.programPoint, heb, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint]
    have eqa := Option.some.inj (hpa.symm.trans hpa')
    have eqb := Option.some.inj (hpb.symm.trans hpb')
    subst eqa; subst eqb
    rcases hbef with ⟨_, hlt | ⟨_, hph⟩⟩
    · change fixedBarrierGen _ a < fixedBarrierGen _ b
      rw [hga, hgb]
      dsimp only at hlt
      by_contra hge
      have hle : kb.val ≤ ka.val := by omega
      rcases Nat.eq_or_lt_of_le hle with hEq | hLt
      · have : ka = kb := Fin.ext hEq.symm; subst kb; omega
      · have := fixed_barInst_strictMono ta (k1 := kb) (k2 := ka) hLt; omega
    · simp at hph
  · intro ret pt use hr hnone
    rcases fixed_barrierReturn_cases ret pt use hr with ⟨_, _, _, rfl, _⟩
    cases hnone
  · intro ret pt use n hr hsome
    rcases fixed_barrierReturn_cases ret pt use hr with ⟨t, k, rfl, rfl, hgen, _⟩
    simp only [Option.some.injEq] at hsome
    subst n
    refine ⟨geometry.threads, geometry.threads_nodup, by decide, ?_, ?_, ?_⟩
    · intro th hth
      obtain ⟨t', rfl⟩ := fixed_thread_eq_geometry hth
      refine ⟨hth, rfl, Or.inl ?_⟩
      obtain ⟨a, haev⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1)
        (hpre := hpre) (profile := profile) t' _ (fnv_barArrive_mem p hpre.noWrap a0 a1 t' k)
      have ha : g.barrierArrival? a = some (⟨thread t', fixedBarInst t' k, 0, 0⟩, ⟨1, some 64, true⟩) := by
        simp [g, ExecutionGraph.barrierArrival?, haev, fBarArriveEvent, Event.barrierArrival?]
      have hga := fixed_barArrive_gen_eq (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) haev
      exact ⟨a, _, _, ha, rfl, rfl, by change fixedBarrierGen _ a = fixedBarrierGen _ ret; rw [hga, hgen]⟩
    · intro a point actual ha _ _ _
      rcases fixed_barrierArrival_cases a point actual ha with ⟨ta, _, rfl, rfl, _, _⟩
      refine ⟨by decide, ?_⟩
      simp only [geometry, LaunchGeometry.threads, List.mem_map]
      refine ⟨coord ta, fnv_coord_mem ta, rfl⟩
    · intro th hth _ _
      obtain ⟨t', rfl⟩ := fixed_thread_eq_geometry hth
      obtain ⟨a, haev⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1)
        (hpre := hpre) (profile := profile) t' _ (fnv_barArrive_mem p hpre.noWrap a0 a1 t' k)
      have ha : g.barrierArrival? a = some (⟨thread t', fixedBarInst t' k, 0, 0⟩, ⟨1, some 64, true⟩) := by
        simp [g, ExecutionGraph.barrierArrival?, haev, fBarArriveEvent, Event.barrierArrival?]
      have hga := fixed_barArrive_gen_eq (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) haev
      exact Or.inl ⟨a, _, _, ha, rfl, rfl, by change fixedBarrierGen _ a = fixedBarrierGen _ ret; rw [hga, hgen]⟩
  · intro ret pt use hr
    rcases fixed_barrierReturn_cases ret pt use hr with ⟨t, k, rfl, rfl, hgen, hrev⟩
    obtain ⟨a, haev⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1)
      (hpre := hpre) (profile := profile) t _ (fnv_barArrive_mem p hpre.noWrap a0 a1 t k)
    have hga := fixed_barArrive_gen_eq (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) haev
    refine ⟨rfl, rfl, a, ?_, ?_⟩
    · simp [g, ExecutionGraph.barrierArrival?, haev, fBarArriveEvent, Event.barrierArrival?]
    · change fixedBarrierGen _ a = fixedBarrierGen _ ret; rw [hga, hgen]

def fnvShuffleInst (t : Tid) (k : Fin 12) : Nat :=
  let L := isWarpLeaderF t
  let b0 := if L then 49 else 44
  let b1 := if L then 57 else 52
  let b2 := if L then 93 else 83
  match k with
  | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 20 | ⟨2, _⟩ => 25 | ⟨3, _⟩ => 30 | ⟨4, _⟩ => 35
  | ⟨5, _⟩ => b0 + 6
  | ⟨6, _⟩ => b1 + 10 | ⟨7, _⟩ => b1 + 14 | ⟨8, _⟩ => b1 + 18 | ⟨9, _⟩ => b1 + 22 | ⟨10, _⟩ => b1 + 26
  | ⟨11, _⟩ => b2 + 8

noncomputable def fnvShuffleRec (a0 a1 : Tid → ℝ) (t : Tid) (k : Fin 12) : ShuffleRecord :=
  let L := isWarpLeaderF t
  let w := tidWarp t
  let l := tidLane t
  let s0_1 := fStage5 a0 ⟨1, by decide⟩ ⟨0, by decide⟩
  let s0_0 := fStage5 a0 ⟨0, by decide⟩ ⟨0, by decide⟩
  let s1_1 := fStage5 a1 ⟨1, by decide⟩ ⟨0, by decide⟩
  let s1_0 := fStage5 a1 ⟨0, by decide⟩ ⟨0, by decide⟩
  match k with
  | ⟨0, _⟩ => ⟨.butterfly, ⟨16, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage0 a0 w l), .real .f32 (fBfly0 a0 w l)⟩
  | ⟨1, _⟩ => ⟨.butterfly, ⟨8, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage1 a0 w l), .real .f32 (fBfly1 a0 w l)⟩
  | ⟨2, _⟩ => ⟨.butterfly, ⟨4, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage2 a0 w l), .real .f32 (fBfly2 a0 w l)⟩
  | ⟨3, _⟩ => ⟨.butterfly, ⟨2, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage3 a0 w l), .real .f32 (fBfly3 a0 w l)⟩
  | ⟨4, _⟩ => ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage4 a0 w l), .real .f32 (fBfly4 a0 w l)⟩
  | ⟨5, _⟩ => ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (if L then s0_0 + s0_1 else s0_0), .real .f32 (ctaSum a0)⟩
  | ⟨6, _⟩ => ⟨.butterfly, ⟨16, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage0 a1 w l), .real .f32 (fBfly0 a1 w l)⟩
  | ⟨7, _⟩ => ⟨.butterfly, ⟨8, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage1 a1 w l), .real .f32 (fBfly1 a1 w l)⟩
  | ⟨8, _⟩ => ⟨.butterfly, ⟨4, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage2 a1 w l), .real .f32 (fBfly2 a1 w l)⟩
  | ⟨9, _⟩ => ⟨.butterfly, ⟨2, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage3 a1 w l), .real .f32 (fBfly3 a1 w l)⟩
  | ⟨10, _⟩ => ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (fStage4 a1 w l), .real .f32 (fBfly4 a1 w l)⟩
  | ⟨11, _⟩ => ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (if L then s1_0 + s1_1 else s1_0), .real .f32 (ctaSum a1)⟩

theorem fnv_shuffle_mem (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (a0 a1 : Tid → ℝ) (t : Tid) (k : Fin 12) :
    ⟨.program ⟨thread t, fnvShuffleInst t k, 0, 0⟩, .shuffle (fnvShuffleRec a0 a1 t k)⟩ ∈
      fixedThreadEventList p noWrap a0 a1 t := by
  fin_cases k <;> by_cases hl : isWarpLeaderF t = true <;>
    simp [hl, fnvShuffleInst, fnvShuffleRec, fixedThreadEventList, fixedForwardData,
      fShflBflyEvent, fShflIdxEvent]

theorem fixed_shuffle_gen_eq {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (id : Nat) (t : Tid) (k : Fin 12)
    (he : (fixedGraph p initial a0 a1 hpre profile).event? id =
      some ⟨.program ⟨thread t, fnvShuffleInst t k, 0, 0⟩, .shuffle (fnvShuffleRec a0 a1 t k)⟩) :
    fixedShuffleGen (fixedBaseGraph p initial a0 a1 hpre profile) id = k.val := by
  simp only [fixedShuffleGen, show (fixedBaseGraph p initial a0 a1 hpre profile).event? id = some _ from he,
    fPointLeader_thread]
  fin_cases k <;> by_cases hl : isWarpLeaderF t = true <;> simp [fnvShuffleInst, hl]

theorem fixed_shuffle_cases {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile} (id : Nat) (pt : ProgramPoint) (r : ShuffleRecord)
    (h : (fixedGraph p initial a0 a1 hpre profile).shuffle? id = some (pt, r)) :
    ∃ (t : Tid) (k : Fin 12),
      pt = ⟨thread t, fnvShuffleInst t k, 0, 0⟩ ∧
      r = fnvShuffleRec a0 a1 t k ∧
      fixedShuffleGen (fixedBaseGraph p initial a0 a1 hpre profile) id = k.val ∧
      (fixedGraph p initial a0 a1 hpre profile).event? id =
        some ⟨.program ⟨thread t, fnvShuffleInst t k, 0, 0⟩, .shuffle (fnvShuffleRec a0 a1 t k)⟩ := by
  simp only [ExecutionGraph.shuffle?] at h
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    have hf := fixed_all_events_form id ev he
    cases hev_eq : ev with
    | mk orig0 kind0 =>
      subst hev_eq
      simp only [Event.shuffle?] at h
      cases orig0 with
      | program p0 =>
        cases kind0 with
        | shuffle rec =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨hp, hr⟩
          subst p0; subst rec
          simp only [FixedEventForm] at hf
          rcases hf.2.2 with ⟨t, _, hmem⟩
          by_cases hl : isWarpLeaderF t = true <;>
            simp [fixedThreadEventList, hl, fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
              fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent] at hmem
          · rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨0, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨0, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨1, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨1, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨2, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨2, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨3, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨3, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨4, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨4, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨5, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨5, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨6, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨6, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨7, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨7, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨8, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨8, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨9, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨9, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨10, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨10, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨11, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨11, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
          · rcases hmem with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨0, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨0, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨1, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨1, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨2, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨2, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨3, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨3, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨4, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨4, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨5, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨5, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨6, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨6, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨7, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨7, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨8, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨8, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨9, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨9, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨10, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨10, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
            · rcases h0 with ⟨hp', hr'⟩; refine ⟨t, ⟨11, by decide⟩, by rw [hp']; simp [fnvShuffleInst, hl], by rw [hr']; simp [fnvShuffleRec, fixedForwardData, hl], fixed_shuffle_gen_eq id t ⟨11, by decide⟩ (by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he), by simpa [hp', hr', fnvShuffleInst, fnvShuffleRec, fixedForwardData, hl] using he⟩
        | _ => simp at h
      | _ => simp at h

theorem fixed_shuffleInst_strictMono (t : Tid) {k1 k2 : Fin 12} (h : k1.val < k2.val) :
    fnvShuffleInst t k1 < fnvShuffleInst t k2 := by
  fin_cases k1 <;> fin_cases k2 <;> by_cases hl : isWarpLeaderF t = true <;>
    simp [fnvShuffleInst, hl] at h ⊢ <;> omega

theorem fixed_control_includes_all (off : BitVec 32) (l : Fin 32) :
    (ShuffleControl.mk off 31 (BitVec.ofInt 32 (-1))).includes l := by
  simp only [ShuffleControl.includes]
  fin_cases l <;> decide

theorem fixed_shufflePartner_bfly16 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨16, 31, BitVec.ofInt 32 (-1)⟩).1 = fXorLane l 16 (by decide) := by
  fin_cases l <;> decide

theorem fixed_shufflePartner_bfly8 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨8, 31, BitVec.ofInt 32 (-1)⟩).1 = fXorLane l 8 (by decide) := by
  fin_cases l <;> decide

theorem fixed_shufflePartner_bfly4 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨4, 31, BitVec.ofInt 32 (-1)⟩).1 = fXorLane l 4 (by decide) := by
  fin_cases l <;> decide

theorem fixed_shufflePartner_bfly2 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨2, 31, BitVec.ofInt 32 (-1)⟩).1 = fXorLane l 2 (by decide) := by
  fin_cases l <;> decide

theorem fixed_shufflePartner_bfly1 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨1, 31, BitVec.ofInt 32 (-1)⟩).1 = fXorLane l 1 (by decide) := by
  fin_cases l <;> decide

theorem fixed_shufflePartner_idx (l : Fin 32) :
    (shufflePartner .index l ⟨0, 31, BitVec.ofInt 32 (-1)⟩).1 = ⟨0, by decide⟩ := by
  fin_cases l <;> decide

theorem fixed_sameWarp_tidWarp {ta tb : Tid}
    (hw : ExecutionGraph.sameWarpThreads (thread ta) (thread tb)) :
    tidWarp ta = tidWarp tb := by
  have hweq : (thread ta).warp = (thread tb).warp := hw.2
  simp only [thread, LaunchGeometry.threadId, Coord3.linear, geometry, coord] at hweq
  apply Fin.ext
  simpa [tidWarp] using hweq

theorem fixed_warpTid_eq (t : Tid) : warpTid (tidWarp t) (tidLane t) = t := warpTid_tid t

theorem fixed_thread_lane (t : Tid) : (thread t).lane = tidLane t := by
  simp [thread, LaunchGeometry.threadId, Coord3.linear, geometry, coord, tidLane]

theorem fixed_shuffle_protocol (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    (fixedGraph p initial a0 a1 hpre profile).ShuffleRules geometry
      (fixedWitness p initial a0 a1 hpre profile).shuffles := by
  let g := fixedGraph p initial a0 a1 hpre profile
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id point record h
    rcases fixed_shuffle_cases id point record h with ⟨t, k, rfl, rfl, _, _⟩
    fin_cases k <;> exact fixed_control_includes_all _ _
  · intro a b pa pb ra rb ha hb hth hgen
    rcases fixed_shuffle_cases a pa ra ha with ⟨ta, ka, rfl, rfl, hga, hea⟩
    rcases fixed_shuffle_cases b pb rb hb with ⟨tb, kb, rfl, rfl, hgb, heb⟩
    have ht : ta = tb := fixed_thread_injective hth
    subst tb
    have hk : ka = kb := Fin.ext (by
      change fixedShuffleGen _ a = fixedShuffleGen _ b at hgen
      rw [hga, hgb] at hgen; exact hgen)
    subst kb
    exact fixed_programPoints p initial a0 a1 hpre profile a b ⟨thread ta, fnvShuffleInst ta ka, 0, 0⟩
      (by simp [g, ExecutionGraph.programPoint, hea, Event.programPoint, EventOrigin.programPoint])
      (by simp [g, ExecutionGraph.programPoint, heb, Event.programPoint, EventOrigin.programPoint])
  · intro a b pa pb ra rb ha hb hpo
    rcases fixed_shuffle_cases a pa ra ha with ⟨ta, ka, rfl, rfl, hga, hea⟩
    rcases fixed_shuffle_cases b pb rb hb with ⟨tb, kb, rfl, rfl, hgb, heb⟩
    obtain ⟨p1, p2, hp1, hp2, hbef⟩ := hpo
    have hpa' : g.programPoint a = some ⟨thread ta, fnvShuffleInst ta ka, 0, 0⟩ := by
      simp [g, ExecutionGraph.programPoint, hea, Event.programPoint, EventOrigin.programPoint]
    have hpb' : g.programPoint b = some ⟨thread tb, fnvShuffleInst tb kb, 0, 0⟩ := by
      simp [g, ExecutionGraph.programPoint, heb, Event.programPoint, EventOrigin.programPoint]
    have eqa := Option.some.inj (hp1.symm.trans hpa')
    have eqb := Option.some.inj (hp2.symm.trans hpb')
    subst eqa; subst eqb
    have ht : ta = tb := fixed_thread_injective hbef.1
    subst tb
    change fixedShuffleGen _ a < fixedShuffleGen _ b
    rw [hga, hgb]
    rcases hbef.2 with hlt | ⟨_, hph⟩
    · dsimp only at hlt
      by_contra hge
      have hle : kb.val ≤ ka.val := by omega
      rcases Nat.eq_or_lt_of_le hle with hEq | hLt
      · have : ka = kb := Fin.ext hEq.symm; subst kb; omega
      · have := fixed_shuffleInst_strictMono ta (k1 := kb) (k2 := ka) hLt; omega
    · simp at hph
  · intro a b pa pb ra rb ha hb _ hgen
    rcases fixed_shuffle_cases a pa ra ha with ⟨ta, ka, rfl, rfl, hga, _⟩
    rcases fixed_shuffle_cases b pb rb hb with ⟨tb, kb, rfl, rfl, hgb, _⟩
    have hk : ka = kb := Fin.ext (by
      change fixedShuffleGen _ a = fixedShuffleGen _ b at hgen
      rw [hga, hgb] at hgen; exact hgen)
    subst kb
    fin_cases ka <;> exact ⟨rfl, rfl⟩
  · intro id point record h th hth _ _
    rcases fixed_shuffle_cases id point record h with ⟨ta, k, rfl, rfl, hga, _⟩
    obtain ⟨tb, rfl⟩ := fixed_thread_eq_geometry hth
    obtain ⟨other, ho⟩ := fnv_event_of_thread_mem (profile := profile) (initial := initial) (hpre := hpre)
      tb _ (fnv_shuffle_mem p hpre.noWrap a0 a1 tb k)
    have hgb := fixed_shuffle_gen_eq other tb k ho
    refine Or.inl ⟨other, ⟨thread tb, fnvShuffleInst tb k, 0, 0⟩, fnvShuffleRec a0 a1 tb k, ?_, rfl, ?_⟩
    · simp [g, ExecutionGraph.shuffle?, ho, Event.shuffle?]
    · change fixedShuffleGen _ other = fixedShuffleGen _ id; rw [hga, hgb]
  · intro a b pa pb ra rb ha hb hwarp hgen hpartner _
    rcases fixed_shuffle_cases a pa ra ha with ⟨ta, ka, rfl, rfl, hga, _⟩
    rcases fixed_shuffle_cases b pb rb hb with ⟨tb, kb, rfl, rfl, hgb, _⟩
    have hk : ka = kb := Fin.ext (by
      change fixedShuffleGen _ a = fixedShuffleGen _ b at hgen
      rw [hga, hgb] at hgen; exact hgen)
    subst kb
    have hw := fixed_sameWarp_tidWarp hwarp
    fin_cases ka
    all_goals
      simp only [fnvShuffleRec, fixed_thread_lane] at hpartner ⊢
    · have hp : tidLane tb = fXorLane (tidLane ta) 16 (by decide) := by
        rw [fixed_shufflePartner_bfly16 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 16 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 8 (by decide) := by
        rw [fixed_shufflePartner_bfly8 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 8 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 4 (by decide) := by
        rw [fixed_shufflePartner_bfly4 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 4 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 2 (by decide) := by
        rw [fixed_shufflePartner_bfly2 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 2 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 1 (by decide) := by
        rw [fixed_shufflePartner_bfly1 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 1 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = ⟨0, by decide⟩ := by
        rw [fixed_shufflePartner_idx (tidLane ta)] at hpartner; exact hpartner
      have hlead : isWarpLeaderF tb = true := by
        have hmod : tb.val % 32 = 0 := by simpa [tidLane] using congrArg Fin.val hp
        simp [isWarpLeaderF, hmod]
      simp only [hlead, ite_true]; exact congrArg (Scalar.real FloatFormat.f32) (fStage5_warps_sum _).symm
    · have hp : tidLane tb = fXorLane (tidLane ta) 16 (by decide) := by
        rw [fixed_shufflePartner_bfly16 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 16 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 8 (by decide) := by
        rw [fixed_shufflePartner_bfly8 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 8 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 4 (by decide) := by
        rw [fixed_shufflePartner_bfly4 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 4 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 2 (by decide) := by
        rw [fixed_shufflePartner_bfly2 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 2 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = fXorLane (tidLane ta) 1 (by decide) := by
        rw [fixed_shufflePartner_bfly1 (tidLane ta)] at hpartner; exact hpartner
      have htb : tb = warpTid (tidWarp ta) (fXorLane (tidLane ta) 1 (by decide)) := by
        rw [← warpTid_tid tb, ← hw, hp]
      rw [htb, tidWarp_warpTid, tidLane_warpTid]; rfl
    · have hp : tidLane tb = ⟨0, by decide⟩ := by
        rw [fixed_shufflePartner_idx (tidLane ta)] at hpartner; exact hpartner
      have hlead : isWarpLeaderF tb = true := by
        have hmod : tb.val % 32 = 0 := by simpa [tidLane] using congrArg Fin.val hp
        simp [isWarpLeaderF, hmod]
      simp only [hlead, ite_true]; exact congrArg (Scalar.real FloatFormat.f32) (fStage5_warps_sum _).symm


end Cutlass.Bug0007CtaReduce
