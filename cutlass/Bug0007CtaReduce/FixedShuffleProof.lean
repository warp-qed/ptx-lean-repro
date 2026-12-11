import Mathlib.Data.Finset.Basic
import cutlass.Bug0007CtaReduce.FixedMemoryProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

-- ============================================================================
-- 1. Shuffle Event Indexing and Classification
-- ============================================================================

def fixedShuffleInst (t : Tid) (k : Fin 12) : Nat :=
  let d0 := if isWarpLeaderF t then 0 else 5
  let d1 := if isWarpLeaderF t then 0 else 10
  match k with
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 20
  | ⟨2, _⟩ => 25
  | ⟨3, _⟩ => 30
  | ⟨4, _⟩ => 35
  | ⟨5, _⟩ => 55 - d0
  | ⟨6, _⟩ => 67 - d0
  | ⟨7, _⟩ => 71 - d0
  | ⟨8, _⟩ => 75 - d0
  | ⟨9, _⟩ => 79 - d0
  | ⟨10, _⟩ => 83 - d0
  | ⟨11, _⟩ => 101 - d1

theorem fixedShuffleInst_strictMono (t : Tid) : StrictMono (fixedShuffleInst t) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> by_cases hl : isWarpLeaderF t = true <;>
    simp [hl, fixedShuffleInst] at hij ⊢

def fixedShuffleRec {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {t : Tid}
    (d : FixedThreadData p noWrap t) (k : Fin 12) : ShuffleRecord :=
  match k with
  | ⟨0, _⟩ => ⟨.butterfly, ⟨16, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 d.in0Val, d.b0s⟩
  | ⟨1, _⟩ => ⟨.butterfly, ⟨8, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (d.in0Val + d.b0), d.b1s⟩
  | ⟨2, _⟩ => ⟨.butterfly, ⟨4, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 ((d.in0Val + d.b0) + d.b1), d.b2s⟩
  | ⟨3, _⟩ => ⟨.butterfly, ⟨2, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (((d.in0Val + d.b0) + d.b1) + d.b2), d.b3s⟩
  | ⟨4, _⟩ => ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 ((((d.in0Val + d.b0) + d.b1) + d.b2) + d.b3), d.b4s⟩
  | ⟨5, _⟩ => ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩,
      .real .f32 (if isWarpLeaderF t then d.s0_0 + d.s0_1 else d.s0_0), d.sh0_outS⟩
  | ⟨6, _⟩ => ⟨.butterfly, ⟨16, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 d.in1Val, d.c0s⟩
  | ⟨7, _⟩ => ⟨.butterfly, ⟨8, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (d.in1Val + d.c0), d.c1s⟩
  | ⟨8, _⟩ => ⟨.butterfly, ⟨4, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 ((d.in1Val + d.c0) + d.c1), d.c2s⟩
  | ⟨9, _⟩ => ⟨.butterfly, ⟨2, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 (((d.in1Val + d.c0) + d.c1) + d.c2), d.c3s⟩
  | ⟨10, _⟩ => ⟨.butterfly, ⟨1, 31, BitVec.ofInt 32 (-1)⟩, .real .f32 ((((d.in1Val + d.c0) + d.c1) + d.c2) + d.c3), d.c4s⟩
  | ⟨11, _⟩ => ⟨.index, ⟨0, 31, BitVec.ofInt 32 (-1)⟩,
      .real .f32 (if isWarpLeaderF t then d.s1_0 + d.s1_1 else d.s1_0), d.sh1_outS⟩

def fixedShuffleEvent {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {t : Tid}
    (d : FixedThreadData p noWrap t) (k : Fin 12) : Event SymbolicByte :=
  ⟨.program ⟨thread t, fixedShuffleInst t k, 0, 0⟩, .shuffle (fixedShuffleRec d k)⟩

theorem fixed_shuffle_mem {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {t : Tid} (d : FixedThreadData p noWrap t) (k : Fin 12) :
    fixedShuffleEvent d k ∈ d.threadEvents := by
  fin_cases k <;>
    simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, FixedThreadData.threadEvents,
      fShflBflyEvent, fShflIdxEvent]

private theorem fixed_shuffle_cases {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (id : Nat) (pt : ProgramPoint) (rec : ShuffleRecord)
    (h : (w.graph (.single e)).shuffle? id = some (pt, rec)) :
    ∃ (t : Tid) (k : Fin 12),
      pt = ⟨thread t, fixedShuffleInst t k, 0, 0⟩ ∧
      rec = fixedShuffleRec (d t) k ∧
      (w.graph (.single e)).event? id = some (fixedShuffleEvent (d t) k) := by
  simp only [ExecutionGraph.shuffle?] at h
  cases he : (w.graph (.single e)).event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    cases horg : ev.origin with
    | program pt' =>
      cases hkind : ev.kind with
      | shuffle rec' =>
        simp only [Event.shuffle?, horg, hkind, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hpt, hrec⟩
        subst hpt; subst hrec
        have hmem := (fixed_graph_events_mem d hd ev).mp (List.mem_of_getElem? he)
        rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
        · subst hstart; simp at horg
        · simp only [FixedThreadData.threadEvents, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, or_assoc] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst0 |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst1 |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst0 <;> cases hst0)) <;>
          (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst1 <;> cases hst1)) <;>
          (try simp [fStartEvent, fMemLoadEvent, fMemStoreEvent, fBarArriveEvent, fBarReturnEvent,
            fExitEvent] at hkind)
          · exact ⟨t, ⟨0, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨1, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨2, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨3, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨4, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨5, by decide⟩, by simp [fShflIdxEvent] at horg; exact horg.symm,
              by simp [fShflIdxEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflIdxEvent]⟩
          · exact ⟨t, ⟨6, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨7, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨8, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨9, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨10, by decide⟩, by simp [fShflBflyEvent] at horg; exact horg.symm,
              by simp [fShflBflyEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflBflyEvent]⟩
          · exact ⟨t, ⟨11, by decide⟩, by simp [fShflIdxEvent] at horg; exact horg.symm,
              by simp [fShflIdxEvent, fixedShuffleRec] at hkind; exact hkind.symm,
              by simp [fixedShuffleEvent, fixedShuffleInst, fixedShuffleRec, fShflIdxEvent]⟩
        · subst hend; simp at horg
        · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
          rcases hobs with ⟨site, _, rfl⟩
          simp [observerEvent] at horg
      | _ => simp [Event.shuffle?, horg, hkind] at h
    | _ => simp [Event.shuffle?, horg] at h

-- ============================================================================
-- 2. Intra-Warp Shuffle Synchronization and Value Transmission
-- ============================================================================

def warpTid (wIdx : Fin 2) (l : Fin 32) : Tid :=
  ⟨32 * wIdx.val + l.val, by have := wIdx.isLt; have := l.isLt; omega⟩

theorem f_thread_warp (wIdx : Fin 2) (l : Fin 32) :
    (thread (warpTid wIdx l)).warp = wIdx.val := by
  have hw := wIdx.isLt; have hl := l.isLt
  simp [thread, geometry, coord, warpTid, LaunchGeometry.threadId, Coord3.linear]
  omega

theorem f_thread_lane (wIdx : Fin 2) (l : Fin 32) :
    (thread (warpTid wIdx l)).lane = l := by
  have hw := wIdx.isLt; have hl := l.isLt
  apply Fin.ext
  simp [thread, geometry, coord, warpTid, LaunchGeometry.threadId, Coord3.linear]

private theorem all_lanes_included (lane : Fin 32) :
    (⟨0, 31, BitVec.ofInt 32 (-1)⟩ : ShuffleControl).includes lane := by
  change (BitVec.ofInt 32 (-1)).getLsbD lane.val = true
  fin_cases lane <;> decide

private theorem fixedShuffleRec_includes {p : Params} {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    {t : Tid} (d : FixedThreadData p noWrap t) (k : Fin 12) (lane : Fin 32) :
    (fixedShuffleRec d k).control.includes lane := by
  fin_cases k <;> exact all_lanes_included lane

theorem fixed_shuffles_align {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (shId : Tid → Fin 12 → Nat)
    (hsh : ∀ t k, (w.graph (.single e)).event? (shId t k) = some (fixedShuffleEvent (d t) k)) :
    ∀ (wIdx : Fin 2) (k : Fin 12) (l1 l2 : Fin 32),
      w.shuffles.generation (shId (warpTid wIdx l1) k) =
        w.shuffles.generation (shId (warpTid wIdx l2) k) := by
  let g := w.graph (.single e)
  have hshInfo : ∀ t k, g.shuffle? (shId t k) =
      some (⟨thread t, fixedShuffleInst t k, 0, 0⟩, fixedShuffleRec (d t) k) := by
    intro t k
    simp [g, ExecutionGraph.shuffle?, hsh t k, fixedShuffleEvent, Event.shuffle?]
  have hmono : ∀ (t : Tid) (i j : Fin 12), i < j →
      w.shuffles.generation (shId t i) < w.shuffles.generation (shId t j) := by
    intro t i j hij
    apply hc.shuffles.generationOrder (shId t i) (shId t j) _ _ _ _ (hshInfo t i) (hshInfo t j)
    exact fixed_po_of_inst_lt (hsh t i) (hsh t j) rfl rfl rfl (fixedShuffleInst_strictMono t hij)
  intro wIdx
  have hstep : ∀ kVal : Nat, kVal < 12 →
      ∃ genPrefix : ∀ j : Fin 12, j.val ≤ kVal → Nat,
        ∀ (j : Fin 12) (hj : j.val ≤ kVal) (l : Fin 32),
          w.shuffles.generation (shId (warpTid wIdx l) j) = genPrefix j hj := by
    intro kVal
    induction kVal with
    | zero =>
      intro _
      obtain ⟨lmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 32))
        (fun l => w.shuffles.generation (shId (warpTid wIdx l) ⟨0, by decide⟩)) ⟨0, Finset.mem_univ _⟩
      have hsync : ∀ l : Fin 32,
          w.shuffles.generation (shId (warpTid wIdx l) ⟨0, by decide⟩) =
          w.shuffles.generation (shId (warpTid wIdx lmin) ⟨0, by decide⟩) := by
        intro l
        have hctrl : (fixedShuffleRec (d (warpTid wIdx lmin)) ⟨0, by decide⟩).control.includes
            (thread (warpTid wIdx l)).lane := fixedShuffleRec_includes _ _ _
        have hsame : ExecutionGraph.sameWarpThreads (thread (warpTid wIdx l)) (thread (warpTid wIdx lmin)) :=
          ⟨by rw [f_thread_cta, f_thread_cta], by rw [f_thread_warp, f_thread_warp]⟩
        rcases hc.shuffles.ready (shId (warpTid wIdx lmin) ⟨0, by decide⟩) _ _ (hshInfo _ _)
            (thread (warpTid wIdx l)) (f_thread_mem_geometry _) hsame hctrl with
          ⟨other, pt', rec', hoth, hth', hgenEq⟩ | ⟨_, hall⟩
        · rcases fixed_shuffle_cases d hd other pt' rec' hoth with ⟨t', m, rfl, rfl, hoth_ev⟩
          have ht : t' = warpTid wIdx l := f_thread_injective hth'
          subst t'
          have hm0 : m = ⟨0, by decide⟩ := by
            by_contra hne
            have h0m : (⟨0, by decide⟩ : Fin 12) < m :=
              Fin.lt_def.mpr (by have := m.isLt; exact Nat.pos_of_ne_zero (fun hm => hne (Fin.ext hm)))
            have hlt := hmono (warpTid wIdx l) ⟨0, by decide⟩ m h0m
            have hle := hmin l (Finset.mem_univ l)
            have heq : other = shId (warpTid wIdx l) m := hc.programPoints other (shId (warpTid wIdx l) m)
              ⟨thread (warpTid wIdx l), fixedShuffleInst (warpTid wIdx l) m, 0, 0⟩
              (by simp [g, ExecutionGraph.programPoint, hoth_ev, fixedShuffleEvent, Event.programPoint, EventOrigin.programPoint])
              (by simp [g, ExecutionGraph.programPoint, hsh (warpTid wIdx l) m, fixedShuffleEvent, Event.programPoint, EventOrigin.programPoint])
            rw [heq] at hgenEq
            omega
          subst hm0
          have h0_ev : (w.graph (.single e)).event? (shId (warpTid wIdx l) (0 : Fin 12)) =
              some (fixedShuffleEvent (d (warpTid wIdx l)) (0 : Fin 12)) := hsh (warpTid wIdx l) (0 : Fin 12)
          have heq : other = shId (warpTid wIdx l) (0 : Fin 12) := hc.programPoints other _
            ⟨thread (warpTid wIdx l), fixedShuffleInst (warpTid wIdx l) (0 : Fin 12), 0, 0⟩
            (by simp [ExecutionGraph.programPoint, hoth_ev, fixedShuffleEvent, Event.programPoint, EventOrigin.programPoint])
            (by simp [ExecutionGraph.programPoint, h0_ev, fixedShuffleEvent, Event.programPoint, EventOrigin.programPoint])
          exact (congrArg w.shuffles.generation heq.symm).trans hgenEq
        · have hlt := hall (shId (warpTid wIdx l) ⟨0, by decide⟩) _ _ (hshInfo _ _) rfl
          have hle := hmin l (Finset.mem_univ l)
          omega
      refine ⟨fun _ _ => w.shuffles.generation (shId (warpTid wIdx lmin) ⟨0, by decide⟩), fun j hj l => ?_⟩
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext (Nat.le_zero.mp hj)
      dsimp only; rw [hj0]; exact hsync l
    | succ k' ih =>
      intro hk12
      obtain ⟨prev, hprev⟩ := ih (by omega)
      let k : Fin 12 := ⟨k' + 1, hk12⟩
      obtain ⟨lmin, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 32))
        (fun l => w.shuffles.generation (shId (warpTid wIdx l) k)) ⟨0, Finset.mem_univ _⟩
      have hsync : ∀ l : Fin 32,
          w.shuffles.generation (shId (warpTid wIdx l) k) =
          w.shuffles.generation (shId (warpTid wIdx lmin) k) := by
        intro l
        have hctrl : (fixedShuffleRec (d (warpTid wIdx lmin)) k).control.includes
            (thread (warpTid wIdx l)).lane := fixedShuffleRec_includes _ _ _
        have hsame : ExecutionGraph.sameWarpThreads (thread (warpTid wIdx l)) (thread (warpTid wIdx lmin)) :=
          ⟨by rw [f_thread_cta, f_thread_cta], by rw [f_thread_warp, f_thread_warp]⟩
        rcases hc.shuffles.ready (shId (warpTid wIdx lmin) k) _ _ (hshInfo _ _)
            (thread (warpTid wIdx l)) (f_thread_mem_geometry _) hsame hctrl with
          ⟨other, pt', rec', hoth, hth', hgenEq⟩ | ⟨_, hall⟩
        · rcases fixed_shuffle_cases d hd other pt' rec' hoth with ⟨t', m, rfl, rfl, hoth_ev⟩
          have ht : t' = warpTid wIdx l := f_thread_injective hth'
          subst t'
          have heq : other = shId (warpTid wIdx l) m := hc.programPoints other (shId (warpTid wIdx l) m)
            ⟨thread (warpTid wIdx l), fixedShuffleInst (warpTid wIdx l) m, 0, 0⟩
            (by simp [g, ExecutionGraph.programPoint, hoth_ev, fixedShuffleEvent, Event.programPoint, EventOrigin.programPoint])
            (by simp [g, ExecutionGraph.programPoint, hsh (warpTid wIdx l) m, fixedShuffleEvent, Event.programPoint, EventOrigin.programPoint])
          rw [heq] at hgenEq
          have hmEq : m = k := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have hmk : m.val ≤ k' := by change m.val < k' + 1 at hlt; omega
              have hprev_l := hprev m hmk l
              have hprev_min := hprev m hmk lmin
              have hm_min := hmono (warpTid wIdx lmin) m k (Fin.lt_def.mpr hlt)
              omega
            · have hkl := hmono (warpTid wIdx l) k m (Fin.lt_def.mpr hgt)
              have hle := hmin l (Finset.mem_univ l)
              omega
          subst hmEq; exact hgenEq
        · have hlt := hall (shId (warpTid wIdx l) k) _ _ (hshInfo _ _) rfl
          have hle := hmin l (Finset.mem_univ l)
          omega
      refine ⟨fun j hj => if hjk : j.val ≤ k' then prev j hjk else w.shuffles.generation (shId (warpTid wIdx lmin) k),
        fun j hj l => ?_⟩
      dsimp only
      split_ifs with hjk
      · exact hprev j hjk l
      · have heqk : j = k := Fin.ext (by change j.val = k' + 1; omega)
        subst heqk; exact hsync l
  obtain ⟨genFn, hgenFn⟩ := hstep 11 (by decide)
  intro k l1 l2
  exact (hgenFn k (by have := k.isLt; omega) l1).trans (hgenFn k (by have := k.isLt; omega) l2).symm

-- ============================================================================
-- 3. Butterfly Partner Identity & 32-Lane Sum Algebra
-- ============================================================================

private def xorLane (l : Fin 32) (mask : Nat) (hm : mask < 32) : Fin 32 :=
  ⟨l.val ^^^ mask, Nat.xor_lt_two_pow (n := 5) l.isLt hm⟩

private theorem bfly_partner_16 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨16, 31, BitVec.ofInt 32 (-1)⟩).1 = xorLane l 16 (by decide) := by
  fin_cases l <;> decide

private theorem bfly_partner_8 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨8, 31, BitVec.ofInt 32 (-1)⟩).1 = xorLane l 8 (by decide) := by
  fin_cases l <;> decide

private theorem bfly_partner_4 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨4, 31, BitVec.ofInt 32 (-1)⟩).1 = xorLane l 4 (by decide) := by
  fin_cases l <;> decide

private theorem bfly_partner_2 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨2, 31, BitVec.ofInt 32 (-1)⟩).1 = xorLane l 2 (by decide) := by
  fin_cases l <;> decide

private theorem bfly_partner_1 (l : Fin 32) :
    (shufflePartner .butterfly l ⟨1, 31, BitVec.ofInt 32 (-1)⟩).1 = xorLane l 1 (by decide) := by
  fin_cases l <;> decide

private theorem xor_16_eq (l : Fin 16) : l.val ^^^ 16 = 16 + l.val := by fin_cases l <;> decide
private theorem xor_8_eq (l : Fin 8) : l.val ^^^ 8 = 8 + l.val := by fin_cases l <;> decide
private theorem xor_4_eq (l : Fin 4) : l.val ^^^ 4 = 4 + l.val := by fin_cases l <;> decide
private theorem xor_2_eq (l : Fin 2) : l.val ^^^ 2 = 2 + l.val := by fin_cases l <;> decide
private theorem xor_1_eq : (0 : Nat) ^^^ 1 = 1 := by decide

private theorem sum_fin_halve {n : Nat} (g : Fin (n + n) → ℝ) :
    ∑ i : Fin (n + n), g i = ∑ j : Fin n, (g ⟨j.val, by omega⟩ + g ⟨n + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  rfl

private theorem bfly_sum_32 (f : Fin 32 → ℝ)
    (s16 s8 s4 s2 s1 : Fin 32 → ℝ)
    (h16 : ∀ l : Fin 32, s16 l = f l + f (xorLane l 16 (by decide)))
    (h8  : ∀ l : Fin 32, s8  l = s16 l + s16 (xorLane l 8 (by decide)))
    (h4  : ∀ l : Fin 32, s4  l = s8  l + s8  (xorLane l 4 (by decide)))
    (h2  : ∀ l : Fin 32, s2  l = s4  l + s4  (xorLane l 2 (by decide)))
    (h1  : ∀ l : Fin 32, s1  l = s2  l + s2  (xorLane l 1 (by decide))) :
    s1 ⟨0, by decide⟩ = ∑ l : Fin 32, f l := by
  have step16 : ∑ l : Fin 32, f l = ∑ l : Fin 16, s16 ⟨l.val, by omega⟩ := by
    change ∑ l : Fin (16 + 16), f l = _
    rw [sum_fin_halve]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h16 ⟨j.val, by omega⟩]
    congr 2; exact Fin.ext (xor_16_eq j).symm
  have step8 : ∑ l : Fin 16, s16 ⟨l.val, by omega⟩ = ∑ l : Fin 8, s8 ⟨l.val, by omega⟩ := by
    change ∑ l : Fin (8 + 8), s16 ⟨l.val, by omega⟩ = _
    rw [sum_fin_halve]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h8 ⟨j.val, by omega⟩]
    congr 2; exact Fin.ext (xor_8_eq j).symm
  have step4 : ∑ l : Fin 8, s8 ⟨l.val, by omega⟩ = ∑ l : Fin 4, s4 ⟨l.val, by omega⟩ := by
    change ∑ l : Fin (4 + 4), s8 ⟨l.val, by omega⟩ = _
    rw [sum_fin_halve]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h4 ⟨j.val, by omega⟩]
    congr 2; exact Fin.ext (xor_4_eq j).symm
  have step2 : ∑ l : Fin 4, s4 ⟨l.val, by omega⟩ = ∑ l : Fin 2, s2 ⟨l.val, by omega⟩ := by
    change ∑ l : Fin (2 + 2), s4 ⟨l.val, by omega⟩ = _
    rw [sum_fin_halve]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2 ⟨j.val, by omega⟩]
    congr 2; exact Fin.ext (xor_2_eq j).symm
  have step1 : ∑ l : Fin 2, s2 ⟨l.val, by omega⟩ = s1 ⟨0, by decide⟩ := by
    rw [Fin.sum_univ_two, h1 ⟨0, by decide⟩]
    congr 2
  exact (step16.trans step8 |>.trans step4 |>.trans step2 |>.trans step1).symm

-- ============================================================================
-- 4. Full Reduction Correctness Across Both CTA Warps
-- ============================================================================

private theorem real_of_eq_scalar {s : Scalar} {x v : ℝ}
    (hs : s = .real .f32 v) (hr : MachineState.real .f32 s = .ok x) : x = v := by
  rw [hs] at hr
  simp [MachineState.real] at hr
  exact hr.symm

private theorem sum64_split_warps (a : Tid → ℝ) :
    (∑ l : Fin 32, a (warpTid ⟨0, by decide⟩ l)) + (∑ l : Fin 32, a (warpTid ⟨1, by decide⟩ l)) =
      ctaSum a := by
  change _ = ∑ t : Fin (32 + 32), a t
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun l _ => congrArg a (Fin.ext (by simp [warpTid])))
    (Finset.sum_congr rfl fun l _ => congrArg a (Fin.ext (by simp [warpTid]; omega)))

theorem fixed_reduce_values {p : Params} {initial : InitialMemory}
    {a0 a1 : Tid → ℝ} (hpre : Pre p initial a0 a1) {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p hpre.noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    ∀ t : Tid, (d t).sh0_out = ctaSum a0 ∧ (d t).sh1_out = ctaSum a1 := by
  let g := w.graph (.single e)
  have hmemSh : ∀ (t : Tid) (k : Fin 12), ∃ id, g.event? id = some (fixedShuffleEvent (d t) k) :=
    fun t k => fixed_event_of_thread_mem (w := w) d hd t _ (fixed_shuffle_mem (d t) k)
  choose shId hsh using hmemSh
  have hshInfo : ∀ t k, g.shuffle? (shId t k) =
      some (⟨thread t, fixedShuffleInst t k, 0, 0⟩, fixedShuffleRec (d t) k) := by
    intro t k; simp [g, ExecutionGraph.shuffle?, hsh t k, fixedShuffleEvent, Event.shuffle?]
  have halign := fixed_shuffles_align hc d hd shId hsh
  have hvalEq : ∀ (wIdx : Fin 2) (k : Fin 12) (l partner : Fin 32),
      (shufflePartner (fixedShuffleRec (d (warpTid wIdx l)) k).mode l
        (fixedShuffleRec (d (warpTid wIdx l)) k).control).1 = partner →
      (fixedShuffleRec (d (warpTid wIdx l)) k).output =
        (fixedShuffleRec (d (warpTid wIdx partner)) k).input := by
    intro wIdx k l partner hp
    have hsame : ExecutionGraph.sameWarpThreads (thread (warpTid wIdx l)) (thread (warpTid wIdx partner)) :=
      ⟨by rw [f_thread_cta, f_thread_cta], by rw [f_thread_warp, f_thread_warp]⟩
    have hctrl : (fixedShuffleRec (d (warpTid wIdx l)) k).control.includes
        (thread (warpTid wIdx partner)).lane := fixedShuffleRec_includes _ _ _
    exact hc.shuffles.value (shId (warpTid wIdx l) k) (shId (warpTid wIdx partner) k) _ _ _ _
      (hshInfo (warpTid wIdx l) k) (hshInfo (warpTid wIdx partner) k)
      hsame (halign wIdx k l partner) (by rw [f_thread_lane, f_thread_lane]; exact hp.symm) hctrl
  have hin := fixed_read_inputs hpre hc d hd
  have hsh0 := fixed_read_round0_shared hpre hc d hd
  have hsh1 := fixed_read_round1_shared hpre hc d hd
  have hwarp0 : ∀ wIdx : Fin 2,
      (d (warpTid wIdx ⟨0, by decide⟩)).warpSum0 = ∑ l : Fin 32, a0 (warpTid wIdx l) := by
    intro wIdx
    let f : Fin 32 → ℝ := fun l => (d (warpTid wIdx l)).in0Val
    let s16 : Fin 32 → ℝ := fun l => f l + (d (warpTid wIdx l)).b0
    let s8  : Fin 32 → ℝ := fun l => s16 l + (d (warpTid wIdx l)).b1
    let s4  : Fin 32 → ℝ := fun l => s8  l + (d (warpTid wIdx l)).b2
    let s2  : Fin 32 → ℝ := fun l => s4  l + (d (warpTid wIdx l)).b3
    let s1  : Fin 32 → ℝ := fun l => s2  l + (d (warpTid wIdx l)).b4
    have hb0 : ∀ l : Fin 32, (d (warpTid wIdx l)).b0 = f (xorLane l 16 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨0, by decide⟩ l _ (bfly_partner_16 l)) (d (warpTid wIdx l)).hb0
    have hb1 : ∀ l : Fin 32, (d (warpTid wIdx l)).b1 = s16 (xorLane l 8 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨1, by decide⟩ l _ (bfly_partner_8 l)) (d (warpTid wIdx l)).hb1
    have hb2 : ∀ l : Fin 32, (d (warpTid wIdx l)).b2 = s8 (xorLane l 4 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨2, by decide⟩ l _ (bfly_partner_4 l)) (d (warpTid wIdx l)).hb2
    have hb3 : ∀ l : Fin 32, (d (warpTid wIdx l)).b3 = s4 (xorLane l 2 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨3, by decide⟩ l _ (bfly_partner_2 l)) (d (warpTid wIdx l)).hb3
    have hb4 : ∀ l : Fin 32, (d (warpTid wIdx l)).b4 = s2 (xorLane l 1 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨4, by decide⟩ l _ (bfly_partner_1 l)) (d (warpTid wIdx l)).hb4
    have hsum := bfly_sum_32 f s16 s8 s4 s2 s1
      (fun l => by simp [s16, hb0]) (fun l => by simp [s8, hb1]) (fun l => by simp [s4, hb2])
      (fun l => by simp [s2, hb3]) (fun l => by simp [s1, hb4])
    have hws : s1 ⟨0, by decide⟩ = (d (warpTid wIdx ⟨0, by decide⟩)).warpSum0 := by
      simp [s1, s2, s4, s8, s16, f, FixedThreadData.warpSum0]
    have hfin : ∑ l : Fin 32, f l = ∑ l : Fin 32, a0 (warpTid wIdx l) :=
      Finset.sum_congr rfl fun l _ => (hin (warpTid wIdx l)).1
    exact hws.symm.trans (hsum.trans hfin)
  have hwarp1 : ∀ wIdx : Fin 2,
      (d (warpTid wIdx ⟨0, by decide⟩)).warpSum1 = ∑ l : Fin 32, a1 (warpTid wIdx l) := by
    intro wIdx
    let f : Fin 32 → ℝ := fun l => (d (warpTid wIdx l)).in1Val
    let s16 : Fin 32 → ℝ := fun l => f l + (d (warpTid wIdx l)).c0
    let s8  : Fin 32 → ℝ := fun l => s16 l + (d (warpTid wIdx l)).c1
    let s4  : Fin 32 → ℝ := fun l => s8  l + (d (warpTid wIdx l)).c2
    let s2  : Fin 32 → ℝ := fun l => s4  l + (d (warpTid wIdx l)).c3
    let s1  : Fin 32 → ℝ := fun l => s2  l + (d (warpTid wIdx l)).c4
    have hc0 : ∀ l : Fin 32, (d (warpTid wIdx l)).c0 = f (xorLane l 16 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨6, by decide⟩ l _ (bfly_partner_16 l)) (d (warpTid wIdx l)).hc0
    have hc1 : ∀ l : Fin 32, (d (warpTid wIdx l)).c1 = s16 (xorLane l 8 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨7, by decide⟩ l _ (bfly_partner_8 l)) (d (warpTid wIdx l)).hc1
    have hc2 : ∀ l : Fin 32, (d (warpTid wIdx l)).c2 = s8 (xorLane l 4 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨8, by decide⟩ l _ (bfly_partner_4 l)) (d (warpTid wIdx l)).hc2
    have hc3 : ∀ l : Fin 32, (d (warpTid wIdx l)).c3 = s4 (xorLane l 2 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨9, by decide⟩ l _ (bfly_partner_2 l)) (d (warpTid wIdx l)).hc3
    have hc4 : ∀ l : Fin 32, (d (warpTid wIdx l)).c4 = s2 (xorLane l 1 (by decide)) :=
      fun l => real_of_eq_scalar (hvalEq wIdx ⟨10, by decide⟩ l _ (bfly_partner_1 l)) (d (warpTid wIdx l)).hc4
    have hsum := bfly_sum_32 f s16 s8 s4 s2 s1
      (fun l => by simp [s16, hc0]) (fun l => by simp [s8, hc1]) (fun l => by simp [s4, hc2])
      (fun l => by simp [s2, hc3]) (fun l => by simp [s1, hc4])
    have hws : s1 ⟨0, by decide⟩ = (d (warpTid wIdx ⟨0, by decide⟩)).warpSum1 := by
      simp [s1, s2, s4, s8, s16, f, FixedThreadData.warpSum1]
    have hfin : ∑ l : Fin 32, f l = ∑ l : Fin 32, a1 (warpTid wIdx l) :=
      Finset.sum_congr rfl fun l _ => (hin (warpTid wIdx l)).2
    exact hws.symm.trans (hsum.trans hfin)
  intro t
  let wIdx : Fin 2 := ⟨t.val / 32, by have := t.isLt; omega⟩
  let l : Fin 32 := ⟨t.val % 32, Nat.mod_lt _ (by decide)⟩
  have htwl : warpTid wIdx l = t := Fin.ext (by simp [warpTid, wIdx, l]; omega)
  have hlead0 : isWarpLeaderF (warpTid wIdx ⟨0, by decide⟩) = true := by
    simp [isWarpLeaderF, warpTid]
  have h0_eq : warpTid ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := Fin.ext (by decide)
  have h1_eq : warpTid ⟨1, by decide⟩ ⟨0, by decide⟩ = ⟨32, by decide⟩ := Fin.ext (by decide)
  constructor
  · have hbr := real_of_eq_scalar
      (hvalEq wIdx ⟨5, by decide⟩ l ⟨0, by decide⟩ (congrArg Prod.fst (shuffle_index_broadcast_zero l)))
      (d (warpTid wIdx l)).hsh0
    simp only [fixedShuffleRec, hlead0, ite_true] at hbr
    have hs := hsh0 (warpTid wIdx ⟨0, by decide⟩)
    rw [← htwl, hbr, hs.1, hs.2, ← h0_eq, ← h1_eq, hwarp0 ⟨0, by decide⟩, hwarp0 ⟨1, by decide⟩]
    exact sum64_split_warps a0
  · have hbr := real_of_eq_scalar
      (hvalEq wIdx ⟨11, by decide⟩ l ⟨0, by decide⟩ (congrArg Prod.fst (shuffle_index_broadcast_zero l)))
      (d (warpTid wIdx l)).hsh1
    simp only [fixedShuffleRec, hlead0, ite_true] at hbr
    have hs := hsh1 (warpTid wIdx ⟨0, by decide⟩)
    rw [← htwl, hbr, hs.1, hs.2, ← h0_eq, ← h1_eq, hwarp1 ⟨0, by decide⟩, hwarp1 ⟨1, by decide⟩]
    exact sum64_split_warps a1

end Cutlass.Bug0007CtaReduce
