import Mathlib.Data.Finset.Basic
import cutlass.Bug0007CtaReduce.FixedTraceProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def fixedBarrierInst (t : Tid) (k : Fin 4) : Nat :=
  let d0 := if isWarpLeaderF t then 0 else 5
  let d1 := if isWarpLeaderF t then 0 else 10
  match k with
  | ⟨0, _⟩ => 49 - d0
  | ⟨1, _⟩ => 57 - d0
  | ⟨2, _⟩ => 93 - d1
  | ⟨3, _⟩ => 103 - d1

theorem fixedBarrierInst_strictMono (t : Tid) : StrictMono (fixedBarrierInst t) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> by_cases hl : isWarpLeaderF t = true <;>
    simp [hl, fixedBarrierInst] at hij ⊢ <;> omega

theorem f_geometry_threadCoords_eq :
    geometry.threadCoords = (List.finRange 64).map coord := by
  decide

theorem f_thread_mem_geometry (t : Tid) : thread t ∈ geometry.threads := by
  change geometry.threadId (coord t) ∈ geometry.threadCoords.map geometry.threadId
  exact List.mem_map.mpr ⟨coord t, geometry.threadCoord_mem (coord t), rfl⟩

theorem f_tidOfThreadId_thread (t : Tid) :
    32 * (thread t).warp + (thread t).lane.val = t.val := by
  have ht := t.isLt
  simp [thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear]
  omega

theorem f_thread_injective {t1 t2 : Tid} (h : thread t1 = thread t2) : t1 = t2 := by
  apply Fin.ext
  have h1 := f_tidOfThreadId_thread t1
  have h2 := f_tidOfThreadId_thread t2
  rw [← h1, ← h2]
  simpa using congrArg (fun x => 32 * x.warp + x.lane.val) h

theorem f_thread_cta (t : Tid) : (thread t).cta = cta0 := by
  simp [thread, geometry, coord, LaunchGeometry.threadId, LaunchGeometry.clusterRank, Coord3.linear, cta0]

theorem fixed_graph_events_mem {p : Params} {initial : InitialMemory} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (ev : Event SymbolicByte) :
    ev ∈ (w.graph (.single e)).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      (∃ t : Tid, ev ∈ (d t).threadEvents) ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ e.observerEvents := by
  dsimp only [ConsistencyWitness.graph, ObservedExecution.toGraph, ObservedExecution.events,
    ExecutionCandidate.events, fixedKernel]
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, f_geometry_threadCoords_eq,
    List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (((h | ⟨th, ⟨t, rfl⟩, hev⟩) | h) | hobs)
    · exact Or.inl h
    · change ev ∈ e.execution.threadEvents (coord t) at hev
      rw [hd t] at hev
      exact Or.inr (Or.inl ⟨t, hev⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr hobs))
  · rintro (h | ⟨t, hev⟩ | h | hobs)
    · exact Or.inl (Or.inl (Or.inl h))
    · rw [← hd t] at hev
      change ev ∈ e.execution.threadEvents (coord t) at hev
      exact Or.inl (Or.inl (Or.inr ⟨coord t, ⟨t, rfl⟩, hev⟩))
    · exact Or.inl (Or.inr h)
    · exact Or.inr hobs

theorem fixed_event_of_thread_mem {p : Params} {initial : InitialMemory} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (t : Tid) (ev : Event SymbolicByte) (hev : ev ∈ (d t).threadEvents) :
    ∃ id, (w.graph (.single e)).event? id = some ev :=
  List.mem_iff_getElem?.mp ((fixed_graph_events_mem d hd ev).mpr (Or.inr (Or.inl ⟨t, hev⟩)))

theorem fixed_po_of_inst_lt {g : ExecutionGraph SymbolicByte} {x y : Nat}
    {ex ey : Event SymbolicByte} {px py : ProgramPoint}
    (hx : g.event? x = some ex) (hy : g.event? y = some ey)
    (hox : ex.origin = .program px) (hoy : ey.origin = .program py)
    (hth : px.thread = py.thread) (hlt : px.instruction < py.instruction) :
    g.po x y :=
  ⟨px, py,
    by simp [ExecutionGraph.programPoint, hx, hox, Event.programPoint, EventOrigin.programPoint],
    by simp [ExecutionGraph.programPoint, hy, hoy, Event.programPoint, EventOrigin.programPoint],
    ⟨hth, Or.inl hlt⟩⟩

theorem fixed_barArrive_mem {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {t : Tid} (d : FixedThreadData p noWrap t) (k : Fin 4) :
    fBarArriveEvent t (fixedBarrierInst t k) ∈ d.threadEvents := by
  fin_cases k <;>
    simp [fixedBarrierInst, FixedThreadData.threadEvents]

theorem fixed_barReturn_mem {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {t : Tid} (d : FixedThreadData p noWrap t) (k : Fin 4) :
    fBarReturnEvent t (fixedBarrierInst t k) ∈ d.threadEvents := by
  fin_cases k <;>
    simp [fixedBarrierInst, FixedThreadData.threadEvents]

private theorem fixed_arrival_cases {p : Params} {initial : InitialMemory} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (id : Nat) (pt : ProgramPoint) (use : BarrierUse)
    (h : (w.graph (.single e)).barrierArrival? id = some (pt, use)) :
    ∃ (t : Tid) (k : Fin 4),
      pt = ⟨thread t, fixedBarrierInst t k, 0, 0⟩ ∧
      use = ⟨1, some 64, true⟩ ∧
      (w.graph (.single e)).event? id = some (fBarArriveEvent t (fixedBarrierInst t k)) := by
  obtain ⟨ev, he, ho, hk⟩ := ExecutionGraph.arrival_info (w.graph (.single e)) id pt use h
  have hmem := (fixed_graph_events_mem d hd ev).mp (List.mem_of_getElem? he)
  rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
  · subst hstart; simp at hk
  · simp only [FixedThreadData.threadEvents, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst0 |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst1 |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst0 <;> cases hst0)) <;>
    (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst1 <;> cases hst1)) <;>
    (simp [fStartEvent, fMemLoadEvent, fMemStoreEvent, fShflBflyEvent, fShflIdxEvent,
      fBarArriveEvent, fBarReturnEvent, fExitEvent] at hk)
    · cases hk
      exact ⟨t, ⟨0, by decide⟩, by simpa [fBarArriveEvent, fixedBarrierInst] using ho.symm, rfl, he⟩
    · cases hk
      exact ⟨t, ⟨1, by decide⟩, by simpa [fBarArriveEvent, fixedBarrierInst] using ho.symm, rfl, he⟩
    · cases hk
      exact ⟨t, ⟨2, by decide⟩, by simpa [fBarArriveEvent, fixedBarrierInst] using ho.symm, rfl, he⟩
    · cases hk
      exact ⟨t, ⟨3, by decide⟩, by simpa [fBarArriveEvent, fixedBarrierInst] using ho.symm, rfl, he⟩
  · subst hend; simp at hk
  · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
    rcases hobs with ⟨site, _, rfl⟩
    simp [observerEvent] at hk

theorem fixed_barriers_synchronize {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p hpre.noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (arrId retId : Tid → Fin 4 → Nat)
    (harr : ∀ t k, (w.graph (.single e)).event? (arrId t k) = some (fBarArriveEvent t (fixedBarrierInst t k)))
    (hret : ∀ t k, (w.graph (.single e)).event? (retId t k) = some (fBarReturnEvent t (fixedBarrierInst t k))) :
    ∃ gen : Fin 4 → Nat,
      StrictMono gen ∧
      (∀ t k, w.barriers.generation (arrId t k) = gen k ∧ w.barriers.generation (retId t k) = gen k) ∧
      (∀ k u t, (w.graph (.single e)).barrierSW w.barriers (arrId u k) (retId t k)) := by
  let g := w.graph (.single e)
  have harrInfo : ∀ t k, g.barrierArrival? (arrId t k) =
      some (⟨thread t, fixedBarrierInst t k, 0, 0⟩, ⟨1, some 64, true⟩) := by
    intro t k; simp [g, ExecutionGraph.barrierArrival?, harr t k, fBarArriveEvent, Event.barrierArrival?]
  have hretInfo : ∀ t k, g.barrierReturn? (retId t k) =
      some (⟨thread t, fixedBarrierInst t k, 1, 1⟩, ⟨1, some 64, true⟩) := by
    intro t k; simp [g, ExecutionGraph.barrierReturn?, hret t k, fBarReturnEvent, Event.barrierReturn?]
  have hretGen : ∀ t k, w.barriers.generation (retId t k) = w.barriers.generation (arrId t k) := by
    intro t k
    obtain ⟨_, _, arr', harr', hgeq⟩ := hc.barriers.pairedReturn (retId t k) _ _ (hretInfo t k)
    rcases fixed_arrival_cases d hd arr' _ _ harr' with ⟨t', k', hpt, _, ha'⟩
    have hpe : (⟨thread t', fixedBarrierInst t' k', 0, 0⟩ : ProgramPoint) =
        ⟨thread t, fixedBarrierInst t k, 0, 0⟩ := hpt.symm
    have heq : arr' = arrId t k := hc.programPoints arr' (arrId t k) ⟨thread t, fixedBarrierInst t k, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, ha', fBarArriveEvent, Event.programPoint, EventOrigin.programPoint, hpe])
      (by simp [ExecutionGraph.programPoint, harr t k, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
    rw [heq] at hgeq
    exact hgeq.symm
  have hmono : ∀ (t : Tid) (i j : Fin 4), i < j →
      w.barriers.generation (arrId t i) < w.barriers.generation (arrId t j) := by
    intro t i j hij
    apply hc.barriers.generationOrder (arrId t i) (arrId t j) _ _ _ _ (harrInfo t i) (harrInfo t j) rfl rfl
    exact fixed_po_of_inst_lt (harr t i) (harr t j) rfl rfl rfl (fixedBarrierInst_strictMono t hij)
  have hstep : ∀ kVal : Nat, kVal < 4 →
      ∃ genPrefix : ∀ j : Fin 4, j.val ≤ kVal → Nat,
        ∀ (j : Fin 4) (hj : j.val ≤ kVal) (t : Tid),
          w.barriers.generation (arrId t j) = genPrefix j hj := by
    intro kVal
    induction kVal with
    | zero =>
      intro _
      obtain ⟨tmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Tid)
        (fun t => w.barriers.generation (arrId t ⟨0, by decide⟩)) ⟨0, Finset.mem_univ _⟩
      have hsync : ∀ t : Tid, w.barriers.generation (arrId t ⟨0, by decide⟩) =
          w.barriers.generation (arrId tmin ⟨0, by decide⟩) := by
        intro t
        have hnotEx : ¬g.exitedBeforeGeneration w.barriers (thread t) 1
            (w.barriers.generation (arrId tmin ⟨0, by decide⟩)) := by
          rintro ⟨_, hall⟩
          have hlt := hall (arrId t ⟨0, by decide⟩) _ _ (harrInfo t ⟨0, by decide⟩) rfl rfl
          have hle := hmin t (Finset.mem_univ t)
          omega
        obtain ⟨arr', harr', _⟩ := ExecutionGraph.full_cta_named_count_synchronizes g geometry w.barriers
          hc.barriers (retId tmin ⟨0, by decide⟩) _ _ (hretInfo tmin ⟨0, by decide⟩) rfl
          (thread t) (f_thread_mem_geometry t) (by rw [f_thread_cta, f_thread_cta])
          (by simpa [hretGen] using hnotEx)
        obtain ⟨pt', use', ha', hpt', _, hgenEq⟩ := harr'
        rcases fixed_arrival_cases d hd arr' pt' use' ha' with ⟨t', m, rfl, _, he_arr'⟩
        have ht : t' = t := f_thread_injective hpt'
        subst t'
        have harrEq : arr' = arrId t m := hc.programPoints arr' (arrId t m) ⟨thread t, fixedBarrierInst t m, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, he_arr', fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
          (by simp [ExecutionGraph.programPoint, harr t m, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
        rw [harrEq, hretGen] at hgenEq
        have hm0 : m = ⟨0, by decide⟩ := by
          by_contra hne
          have h0m : (⟨0, by decide⟩ : Fin 4) < m := Fin.lt_def.mpr (by have := m.isLt; exact Nat.pos_of_ne_zero (fun hm => hne (Fin.ext hm)))
          have hlt := hmono t ⟨0, by decide⟩ m h0m
          have hle := hmin t (Finset.mem_univ t)
          omega
        subst hm0; exact hgenEq
      refine ⟨fun _ _ => w.barriers.generation (arrId tmin ⟨0, by decide⟩), fun j hj t => ?_⟩
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.le_zero.mp hj)
      dsimp only
      rw [hj0]; exact hsync t
    | succ k' ih =>
      intro hk4
      obtain ⟨prev, hprev⟩ := ih (by omega)
      let k : Fin 4 := ⟨k' + 1, hk4⟩
      obtain ⟨tmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Tid)
        (fun t => w.barriers.generation (arrId t k)) ⟨0, Finset.mem_univ _⟩
      have hsync : ∀ t : Tid, w.barriers.generation (arrId t k) = w.barriers.generation (arrId tmin k) := by
        intro t
        have hnotEx : ¬g.exitedBeforeGeneration w.barriers (thread t) 1 (w.barriers.generation (arrId tmin k)) := by
          rintro ⟨_, hall⟩
          have hlt := hall (arrId t k) _ _ (harrInfo t k) rfl rfl
          have hle := hmin t (Finset.mem_univ t)
          omega
        obtain ⟨arr', harr', _⟩ := ExecutionGraph.full_cta_named_count_synchronizes g geometry w.barriers
          hc.barriers (retId tmin k) _ _ (hretInfo tmin k) rfl
          (thread t) (f_thread_mem_geometry t) (by rw [f_thread_cta, f_thread_cta])
          (by simpa [hretGen] using hnotEx)
        obtain ⟨pt', use', ha', hpt', _, hgenEq⟩ := harr'
        rcases fixed_arrival_cases d hd arr' pt' use' ha' with ⟨t', m, rfl, _, he_arr'⟩
        have ht : t' = t := f_thread_injective hpt'
        subst t'
        have harrEq : arr' = arrId t m := hc.programPoints arr' (arrId t m) ⟨thread t, fixedBarrierInst t m, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, he_arr', fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
          (by simp [ExecutionGraph.programPoint, harr t m, fBarArriveEvent, Event.programPoint, EventOrigin.programPoint])
        rw [harrEq, hretGen] at hgenEq
        have hmEq : m = k := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hmk : m.val ≤ k' := by change m.val < k' + 1 at hlt; omega
            have hprev_t := hprev m hmk t
            have hprev_min := hprev m hmk tmin
            have hm_min := hmono tmin m k (Fin.lt_def.mpr hlt)
            omega
          · have hkt := hmono t k m (Fin.lt_def.mpr hgt)
            have hle := hmin t (Finset.mem_univ t)
            omega
        subst hmEq; exact hgenEq
      refine ⟨fun j hj => if hjk : j.val ≤ k' then prev j hjk else w.barriers.generation (arrId tmin k),
        fun j hj t => ?_⟩
      dsimp only
      split_ifs with hjk
      · exact hprev j hjk t
      · have heqk : j = k := Fin.ext (by change j.val = k' + 1; omega)
        subst heqk; exact hsync t
  obtain ⟨genFn, hgenFn⟩ := hstep 3 (by decide)
  let gen : Fin 4 → Nat := fun k => genFn k (by have := k.isLt; omega)
  refine ⟨gen, ?_, ?_, ?_⟩
  · intro i j hij
    have hi := hgenFn i (by have := i.isLt; omega) 0
    have hj := hgenFn j (by have := j.isLt; omega) 0
    have hm := hmono 0 i j hij
    dsimp [gen]; omega
  · intro t k
    have hg := hgenFn k (by have := k.isLt; omega) t
    exact ⟨hg, (hretGen t k).trans hg⟩
  · intro k u t
    have hgu := hgenFn k (by have := k.isLt; omega) u
    have hgt := (hretGen t k).trans (hgenFn k (by have := k.isLt; omega) t)
    exact ⟨fBarArriveEvent u (fixedBarrierInst u k), fBarReturnEvent t (fixedBarrierInst t k),
      ⟨thread u, fixedBarrierInst u k, 0, 0⟩, ⟨thread t, fixedBarrierInst t k, 1, 1⟩,
      ⟨1, some 64, true⟩, ⟨1, some 64, true⟩,
      harr u k, hret t k, rfl, rfl, rfl, rfl, by rw [f_thread_cta, f_thread_cta], rfl,
      by simp only [hgu, hgt]⟩

end Cutlass.Bug0007CtaReduce
