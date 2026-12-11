import cutlass.Bug0007CtaReduce.FixedNonvacuityProtocol

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 400000
set_option maxRecDepth 32768

-- ============================================================================
-- 5. Strict rank monotonicity across po, sw, base, cause, rf, co, fr
-- ============================================================================

section RankMonotonicity
variable {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile}

private theorem fixed_ev_barPhase_mem {ev : Event SymbolicByte} {pt : ProgramPoint}
    (hmem : ∃ t : Tid, ev ∈ fixedThreadEventList p hpre.noWrap a0 a1 t)
    (horig : ev.origin = .program pt) :
    let leader := fPointLeader pt
    let b0 := if leader then 49 else 44
    let b1 := if leader then 57 else 52
    let b2 := if leader then 93 else 83
    let b3 := if leader then 103 else 93
    (pt.instruction = b0 → (fIsArriveKind ev.kind = true ↔ pt.phase = 0) ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∧
    (pt.instruction = b1 → (fIsArriveKind ev.kind = true ↔ pt.phase = 0) ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∧
    (pt.instruction = b2 → (fIsArriveKind ev.kind = true ↔ pt.phase = 0) ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∧
    (pt.instruction = b3 → (fIsArriveKind ev.kind = true ↔ pt.phase = 0) ∧ (pt.phase = 0 ∨ pt.phase = 1)) ∧
    pt.instruction < 120 ∧
    (pt.phase = 0 ∨ pt.phase = 1) ∧
    (pt.phase = 1 → fIsArriveKind ev.kind = false ∧
      (pt.instruction = b0 ∨ pt.instruction = b1 ∨ pt.instruction = b2 ∨ pt.instruction = b3)) := by
  rcases hmem with ⟨t, ht⟩
  by_cases hl : isWarpLeaderF t = true <;>
    simp [fixedThreadEventList, hl, fStartEvent, fMemLoadEvent, fShflBflyEvent, fShflIdxEvent,
      fMemStoreEvent, fBarArriveEvent, fBarReturnEvent, fExitEvent] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases horig <;>
    simp [fPointLeader_thread, hl, fIsArriveKind]

private def pureEvRank (leader : Bool) (inst : Nat) (arr : Bool) : Nat :=
  let b0 := if leader then 49 else 44
  let b1 := if leader then 57 else 52
  let b2 := if leader then 93 else 83
  let b3 := if leader then 103 else 93
  if inst < b0 then 100 + inst
  else if inst = b0 then if arr then 300 else 400
  else if inst < b1 then 500 + inst
  else if inst = b1 then if arr then 700 else 800
  else if inst < b2 then 900 + inst
  else if inst = b2 then if arr then 1100 else 1200
  else if inst < b3 then 1300 + inst
  else if inst = b3 then if arr then 1500 else 1600
  else 1700 + inst

private theorem pureEvRank_true_le_false (leader : Bool) (i : Nat) :
    pureEvRank leader i true ≤ pureEvRank leader i false := by
  cases leader <;> simp only [pureEvRank] <;> split_ifs <;> omega

private theorem pureEvRank_le_false (leader : Bool) (i : Nat) (a : Bool) :
    pureEvRank leader i a ≤ pureEvRank leader i false := by
  cases a
  · exact Nat.le_refl _
  · exact pureEvRank_true_le_false leader i

private theorem pureEvRank_true_le (leader : Bool) (i : Nat) (a : Bool) :
    pureEvRank leader i true ≤ pureEvRank leader i a := by
  cases a
  · exact pureEvRank_true_le_false leader i
  · exact Nat.le_refl _

private theorem pureEvRank_false_lt_succ_true (leader : Bool) {i : Nat} (hi : i < 120) :
    pureEvRank leader i false < pureEvRank leader (i + 1) true := by
  cases leader
  · unfold pureEvRank
    dsimp only
    by_cases h44 : i < 43
    · have h1 : i < 44 := by omega
      have h2 : i + 1 < 44 := by omega
      simp [h1, h2]
    · by_cases h44e : i = 43
      · subst h44e; decide
      · by_cases h44' : i = 44
        · subst h44'; decide
        · by_cases h52 : i < 51
          · have : ¬(i < 44) ∧ i ≠ 44 ∧ i < 52 ∧ ¬(i + 1 < 44) ∧ i + 1 ≠ 44 ∧ i + 1 < 52 := by omega
            simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
          · by_cases h51 : i = 51
            · subst h51; decide
            · by_cases h52' : i = 52
              · subst h52'; decide
              · by_cases h83 : i < 82
                · have : ¬(i < 44) ∧ i ≠ 44 ∧ ¬(i < 52) ∧ i ≠ 52 ∧ i < 83 ∧
                      ¬(i + 1 < 44) ∧ i + 1 ≠ 44 ∧ ¬(i + 1 < 52) ∧ i + 1 ≠ 52 ∧ i + 1 < 83 := by omega
                  simp [this]
                · by_cases h82 : i = 82
                  · subst h82; decide
                  · by_cases h83' : i = 83
                    · subst h83'; decide
                    · by_cases h93 : i < 92
                      · have : ¬(i < 44) ∧ i ≠ 44 ∧ ¬(i < 52) ∧ i ≠ 52 ∧ ¬(i < 83) ∧ i ≠ 83 ∧ i < 93 ∧
                            ¬(i + 1 < 44) ∧ i + 1 ≠ 44 ∧ ¬(i + 1 < 52) ∧ i + 1 ≠ 52 ∧ ¬(i + 1 < 83) ∧ i + 1 ≠ 83 ∧ i + 1 < 93 := by omega
                        simp [this]
                      · by_cases h92 : i = 92
                        · subst h92; decide
                        · by_cases h93' : i = 93
                          · subst h93'; decide
                          · have : ¬(i < 44) ∧ i ≠ 44 ∧ ¬(i < 52) ∧ i ≠ 52 ∧ ¬(i < 83) ∧ i ≠ 83 ∧ ¬(i < 93) ∧ i ≠ 93 ∧
                                ¬(i + 1 < 44) ∧ i + 1 ≠ 44 ∧ ¬(i + 1 < 52) ∧ i + 1 ≠ 52 ∧ ¬(i + 1 < 83) ∧ i + 1 ≠ 83 ∧ ¬(i + 1 < 93) ∧ i + 1 ≠ 93 := by omega
                            simp [this]
  · unfold pureEvRank
    dsimp only
    by_cases h49 : i < 48
    · have h1 : i < 49 := by omega
      have h2 : i + 1 < 49 := by omega
      simp [h1, h2]
    · by_cases h48 : i = 48
      · subst h48; decide
      · by_cases h49' : i = 49
        · subst h49'; decide
        · by_cases h57 : i < 56
          · have : ¬(i < 49) ∧ i ≠ 49 ∧ i < 57 ∧ ¬(i + 1 < 49) ∧ i + 1 ≠ 49 ∧ i + 1 < 57 := by omega
            simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2]
          · by_cases h56 : i = 56
            · subst h56; decide
            · by_cases h57' : i = 57
              · subst h57'; decide
              · by_cases h93 : i < 92
                · have : ¬(i < 49) ∧ i ≠ 49 ∧ ¬(i < 57) ∧ i ≠ 57 ∧ i < 93 ∧
                      ¬(i + 1 < 49) ∧ i + 1 ≠ 49 ∧ ¬(i + 1 < 57) ∧ i + 1 ≠ 57 ∧ i + 1 < 93 := by omega
                  simp [this]
                · by_cases h92 : i = 92
                  · subst h92; decide
                  · by_cases h93' : i = 93
                    · subst h93'; decide
                    · by_cases h103 : i < 102
                      · have : ¬(i < 49) ∧ i ≠ 49 ∧ ¬(i < 57) ∧ i ≠ 57 ∧ ¬(i < 93) ∧ i ≠ 93 ∧ i < 103 ∧
                            ¬(i + 1 < 49) ∧ i + 1 ≠ 49 ∧ ¬(i + 1 < 57) ∧ i + 1 ≠ 57 ∧ ¬(i + 1 < 93) ∧ i + 1 ≠ 93 ∧ i + 1 < 103 := by omega
                        simp [this]
                      · by_cases h102 : i = 102
                        · subst h102; decide
                        · by_cases h103' : i = 103
                          · subst h103'; decide
                          · have : ¬(i < 49) ∧ i ≠ 49 ∧ ¬(i < 57) ∧ i ≠ 57 ∧ ¬(i < 93) ∧ i ≠ 93 ∧ ¬(i < 103) ∧ i ≠ 103 ∧
                                ¬(i + 1 < 49) ∧ i + 1 ≠ 49 ∧ ¬(i + 1 < 57) ∧ i + 1 ≠ 57 ∧ ¬(i + 1 < 93) ∧ i + 1 ≠ 93 ∧ ¬(i + 1 < 103) ∧ i + 1 ≠ 103 := by omega
                            simp [this]

private theorem pureEvRank_lt_of_inst_lt (leader : Bool) {ix iy : Nat} (ax ay : Bool)
    (hlt : ix < iy) (hiy : iy < 120) :
    pureEvRank leader ix ax < pureEvRank leader iy ay := by
  have hstep : ∀ d, ∀ x, x + d + 1 < 120 →
      pureEvRank leader x false < pureEvRank leader (x + d + 1) true := by
    intro d
    induction d with
    | zero =>
      intro x hx
      exact pureEvRank_false_lt_succ_true leader (by omega)
    | succ d ih =>
      intro x hx
      have h1 := ih x (by omega)
      have h2 := pureEvRank_true_le_false leader (x + d + 1)
      have h3 := pureEvRank_false_lt_succ_true leader (i := x + d + 1) (by omega)
      rw [show x + (d + 1) + 1 = x + d + 1 + 1 by omega]
      omega
  have h1 := pureEvRank_le_false leader ix ax
  have h2 := hstep (iy - ix - 1) ix (by omega)
  have heq : ix + (iy - ix - 1) + 1 = iy := by omega
  rw [heq] at h2
  have h3 := pureEvRank_true_le leader iy ay
  omega

private theorem pureEvRank_lt_of_eq_bar (leader : Bool) (inst : Nat) :
    let b0 := if leader then 49 else 44
    let b1 := if leader then 57 else 52
    let b2 := if leader then 93 else 83
    let b3 := if leader then 103 else 93
    (inst = b0 ∨ inst = b1 ∨ inst = b2 ∨ inst = b3) →
    pureEvRank leader inst true < pureEvRank leader inst false := by
  cases leader <;> (dsimp only; intro h; rcases h with rfl | rfl | rfl | rfl <;> decide)

private theorem fixedEvRank_program_eq (ev : Event SymbolicByte) (pt : ProgramPoint)
    (ho : ev.origin = .program pt) :
    fixedEvRank ev = pureEvRank (fPointLeader pt) pt.instruction (fIsArriveKind ev.kind) := by
  simp only [fixedEvRank, ho, pureEvRank]

theorem fixed_po_lt {x y : Nat}
    (hpo : (fixedGraph p initial a0 a1 hpre profile).po x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  obtain ⟨px, py, hpx, hpy, hbef⟩ := hpo
  simp only [ExecutionGraph.programPoint] at hpx hpy
  cases hx : (fixedGraph p initial a0 a1 hpre profile).event? x with
  | none => simp [hx] at hpx
  | some ex =>
    cases hy : (fixedGraph p initial a0 a1 hpre profile).event? y with
    | none => simp [hy] at hpy
    | some ey =>
      simp only [hx, hy, Option.bind_some] at hpx hpy
      have hfx := fixed_all_events_form x ex hx
      have hfy := fixed_all_events_form y ey hy
      cases ox : ex.origin with
      | program px0 =>
        cases oy : ey.origin with
        | program py0 =>
          simp only [ox, oy, Event.programPoint, EventOrigin.programPoint, Option.some.injEq] at hpx hpy
          subst hpx; subst hpy
          simp only [FixedEventForm, ox] at hfx
          simp only [FixedEventForm, oy] at hfy
          obtain ⟨tx, _, hmx⟩ := hfx.2.2
          obtain ⟨ty, _, hmy⟩ := hfy.2.2
          have hbarx := fixed_ev_barPhase_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) ⟨tx, hmx⟩ ox
          have hbary := fixed_ev_barPhase_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) ⟨ty, hmy⟩ oy
          have hiy := hbary.2.2.2.2.1
          have hlead : fPointLeader py0 = fPointLeader px0 := by simp only [fPointLeader, hbef.1]
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? x = some ex from hx,
            show (fixedBaseGraph p initial a0 a1 hpre profile).event? y = some ey from hy,
            fixedEvRank_program_eq ex px0 ox, fixedEvRank_program_eq ey py0 oy, hlead]
          rcases hbef.2 with hlt | ⟨heq, hph⟩
          · exact pureEvRank_lt_of_inst_lt (fPointLeader px0) (fIsArriveKind ex.kind) (fIsArriveKind ey.kind) hlt hiy
          · dsimp only at hbarx hbary
            rw [hlead] at hbary
            have hpx01 := hbarx.2.2.2.2.2.1
            have hpy01 := hbary.2.2.2.2.2.1
            have hpx_zero : px0.phase = 0 := by omega
            have hpy_one : py0.phase = 1 := by omega
            have ⟨hay_false, hinst⟩ := hbary.2.2.2.2.2.2 hpy_one
            rw [← heq] at hinst
            have hax_true : fIsArriveKind ex.kind = true := by
              rcases hinst with h0 | h1 | h2 | h3
              · exact (hbarx.1 h0).1.mpr hpx_zero
              · exact (hbarx.2.1 h1).1.mpr hpx_zero
              · exact (hbarx.2.2.1 h2).1.mpr hpx_zero
              · exact (hbarx.2.2.2.1 h3).1.mpr hpx_zero
            rw [heq, hax_true, hay_false]
            rw [heq] at hinst
            exact pureEvRank_lt_of_eq_bar (fPointLeader px0) py0.instruction hinst
        | _ => simp [oy, Event.programPoint, EventOrigin.programPoint] at hpy
      | _ => simp [ox, Event.programPoint, EventOrigin.programPoint] at hpx

private theorem fixed_barrierSW_lt {x y : Nat}
    (hsw : (fixedGraph p initial a0 a1 hpre profile).barrierSW
      (fixedWitness p initial a0 a1 hpre profile).barriers x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  obtain ⟨ea, eb, pa, pr, ua, ur, hea_ev, heb_ev, hoa, hob, hka, hkb, _, _, hgen⟩ := hsw
  have ha : (fixedGraph p initial a0 a1 hpre profile).barrierArrival? x = some (pa, ua) := by
    simp [ExecutionGraph.barrierArrival?, hea_ev, Event.barrierArrival?, hoa, hka]
  have hr : (fixedGraph p initial a0 a1 hpre profile).barrierReturn? y = some (pr, ur) := by
    simp [ExecutionGraph.barrierReturn?, heb_ev, Event.barrierReturn?, hob, hkb]
  rcases fixed_barrierArrival_cases x pa ua ha with ⟨ta, ka, _, _, hga, hea⟩
  rcases fixed_barrierReturn_cases y pr ur hr with ⟨tb, kb, _, _, hgb, heb⟩
  have hgen' : fixedBarrierGen (fixedBaseGraph p initial a0 a1 hpre profile) x =
      fixedBarrierGen (fixedBaseGraph p initial a0 a1 hpre profile) y := hgen
  have hk : ka = kb := Fin.ext (by rw [hga, hgb] at hgen'; exact hgen')
  subst kb
  simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? x = some _ from hea,
    show (fixedBaseGraph p initial a0 a1 hpre profile).event? y = some _ from heb]
  fin_cases ka <;>
    by_cases hla : isWarpLeaderF ta = true <;>
    by_cases hlb : isWarpLeaderF tb = true <;>
    simp [fixedEvRank, fBarArriveEvent, fBarReturnEvent, fixedBarInst, fPointLeader_thread,
      hla, hlb, fIsArriveKind]

private theorem fixed_program_ev_rank_bounds {x : Nat} {ev : Event SymbolicByte} {pt : ProgramPoint}
    (he : (fixedGraph p initial a0 a1 hpre profile).event? x = some ev)
    (ho : ev.origin = .program pt) :
    100 ≤ fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x ∧
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x < 2000 := by
  have hf := fixed_all_events_form x ev he
  simp only [FixedEventForm, ho] at hf
  have hlt120 := (fixed_ev_barPhase_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1)
    (hpre := hpre) ⟨hf.2.2.choose, hf.2.2.choose_spec.2⟩ ho).2.2.2.2.1
  simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? x = some ev from he,
    fixedEvRank, ho]
  split_ifs <;> omega

private theorem fixed_completionSW_lt {x y : Nat}
    (hc : (fixedGraph p initial a0 a1 hpre profile).completionSW x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  rcases hc with
      ⟨a, b, pt, launch, ha, hb, hoa, _, hob, hkb, _⟩ |
      ⟨a, b, launch, addr, ha, hb, hoa, hka, hob, _⟩ |
      ⟨a, b, pt, launch, ha, hb, hoa, hka, hob, _, _⟩ |
      ⟨a, b, th, inst, ag, sl, launch, ha, _, hoa, _⟩
  · have hx := (fixed_program_ev_rank_bounds (p := p) (initial := initial) (a0 := a0) (a1 := a1)
      (hpre := hpre) (profile := profile) ha hoa).2
    rcases b with ⟨ob, kb⟩
    simp only at hob hkb
    subst hob; subst hkb
    simpa [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? y =
        some ⟨.boundary launch, .boundary .kernelEnd⟩ from hb, fixedEvRank] using hx
  · rcases a with ⟨oa, ka⟩; rcases b with ⟨ob, kb⟩
    simp only at hoa hka hob
    subst hoa; subst hka; subst hob
    simp [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? x =
        some ⟨.boundary launch, .boundary .kernelEnd⟩ from ha,
      show (fixedBaseGraph p initial a0 a1 hpre profile).event? y =
        some ⟨.observer launch addr, kb⟩ from hb, fixedEvRank]
  · have hy := (fixed_program_ev_rank_bounds (p := p) (initial := initial) (a0 := a0) (a1 := a1)
      (hpre := hpre) (profile := profile) hb hob).1
    rcases a with ⟨oa, ka⟩
    simp only at hoa hka
    subst hoa; subst hka
    have ha0 : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x = 0 := by
      simp [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? x =
        some ⟨.boundary launch, .boundary .kernelStart⟩ from ha, fixedEvRank]
    omega
  · have hf := fixed_all_events_form x a ha
    simp only [FixedEventForm, hoa] at hf
    exact False.elim hf.1

private theorem fixed_no_releaseFence {f : Nat} {ev : Event SymbolicByte}
    (he : (fixedGraph p initial a0 a1 hpre profile).event? f = some ev)
    (hrf : ev.releaseFence) : False := by
  have hf := fixed_all_events_form f ev he
  cases hk : ev.kind <;> simp_all [FixedEventForm, Event.releaseFence]

private theorem fixed_no_ordinaryReleasePattern {first w : Nat}
    (hrel : (fixedGraph p initial a0 a1 hpre profile).ordinaryReleasePattern first w) : False := by
  rcases hrel with ⟨_, _, e, he, hre⟩ | ⟨_, _, ⟨e, he, hrf⟩ | ⟨_, e, _, _, he, _, _, hre⟩⟩
  · rw [fixed_no_release first e he] at hre; cases hre
  · exact fixed_no_releaseFence he hrf
  · rw [fixed_no_release first e he] at hre; cases hre

private theorem fixed_no_acquireReleaseSW {x y : Nat}
    (har : (fixedGraph p initial a0 a1 hpre profile).acquireReleaseSW x y) : False := by
  obtain ⟨_, _, hrel, _, _, _⟩ := har
  exact fixed_no_ordinaryReleasePattern hrel

private theorem fixed_no_asyncReleasePattern {first write : Nat}
    (h : (fixedGraph p initial a0 a1 hpre profile).asyncReleasePattern first write) : False := by
  obtain ⟨issue, heff, _⟩ := ExecutionGraph.async_release_has_real_issue _ _ _ h
  obtain ⟨_, _, _, hi, _⟩ := heff
  rw [fixed_no_asyncIssue] at hi
  cases hi

private theorem fixed_copyAwareOrder_lt {x y : Nat}
    (hc : (fixedGraph p initial a0 a1 hpre profile).copyAwareOrder
      (fixedWitness p initial a0 a1 hpre profile).barriers
      (fixedWitness p initial a0 a1 hpre profile).mbarriers x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  rcases hc with hord | hcar | hmb | hass | hcrw | hgrp
  · rcases hord with hsc | hbar | har | hcomp
    · cases hsc
    · exact fixed_barrierSW_lt hbar
    · exact False.elim (fixed_no_acquireReleaseSW har)
    · exact fixed_completionSW_lt hcomp
  · obtain ⟨_, _, hrel, _, _, _⟩ := hcar
    rcases hrel with hordRel | hasync
    · exact False.elim (fixed_no_ordinaryReleasePattern hordRel)
    · exact False.elim (fixed_no_asyncReleasePattern hasync)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm, _⟩ := hmb
    rw [fixed_no_mbarrier] at hm
    cases hm
  · obtain ⟨_, _, _, _, hi, _⟩ := hass
    rw [fixed_no_asyncIssue] at hi
    cases hi
  · obtain ⟨_, _, _, _, _, hi, _⟩ := hcrw
    rw [fixed_no_asyncIssue] at hi
    cases hi
  · obtain ⟨_, _, _, _, _, _, hw, _⟩ := hgrp
    rw [fixed_no_asyncWait] at hw
    cases hw

private theorem fixed_copyAwareBase_lt {x y : Nat}
    (hbase : (fixedGraph p initial a0 a1 hpre profile).copyAwareBaseCausality
      (fixedWitness p initial a0 a1 hpre profile).barriers
      (fixedWitness p initial a0 a1 hpre profile).mbarriers x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  induction hbase with
  | edge h =>
    rcases h with hpo | hc
    · exact fixed_po_lt hpo
    · exact fixed_copyAwareOrder_lt hc
  | tail _ h ih =>
    rcases h with hpo | hc
    · exact Nat.lt_trans ih (fixed_po_lt hpo)
    · exact Nat.lt_trans ih (fixed_copyAwareOrder_lt hc)

private theorem fixed_base_lt {x y : Nat}
    (hbase : (fixedWitness p initial a0 a1 hpre profile).base (fixedObserved p initial a0 a1 hpre profile) x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  change (fixedGraph p initial a0 a1 hpre profile).wgmmaAwareBaseCausality
    (fixedWitness p initial a0 a1 hpre profile).barriers
    (fixedWitness p initial a0 a1 hpre profile).mbarriers x y at hbase
  induction hbase with
  | edge h =>
    rcases h with hc | hw
    · exact fixed_copyAwareBase_lt hc
    · obtain ⟨_, e, _, _, _, _, he, hk, _⟩ := hw
      have hf := fixed_all_events_form _ e he
      rcases e with ⟨orig, kind⟩
      cases kind with
      | proxyFence _ => exact False.elim hf.2.1
      | _ => cases hk
  | tail _ h ih =>
    rcases h with hc | hw
    · exact Nat.lt_trans ih (fixed_copyAwareBase_lt hc)
    · obtain ⟨_, e, _, _, _, _, he, hk, _⟩ := hw
      have hf := fixed_all_events_form _ e he
      rcases e with ⟨orig, kind⟩
      cases kind with
      | proxyFence _ => exact False.elim hf.2.1
      | _ => cases hk

private theorem fixed_no_proxyFence_kind {f : Nat} {ev : Event SymbolicByte} {pf : ProxyFence}
    (he : (fixedGraph p initial a0 a1 hpre profile).event? f = some ev)
    (hk : ev.kind = .proxyFence pf) : False := by
  have hf := fixed_all_events_form f ev he
  rcases ev with ⟨orig, kind⟩
  cases orig <;> cases kind <;> simp_all [FixedEventForm]

private theorem fixed_proxyPreservedBase_lt {byte : PhysicalByte} {x y : Nat}
    (hp : (fixedGraph p initial a0 a1 hpre profile).proxyPreservedBaseFor
      ((fixedWitness p initial a0 a1 hpre profile).base (fixedObserved p initial a0 a1 hpre profile))
      byte x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  rcases hp with (hbid | hdir) | hcomp
  · obtain ⟨_, _, _, _, _, _, _, _, hcase⟩ := hbid
    rcases hcase with ⟨_, _, _, hbase⟩ | ⟨_, _, _, hbase⟩ | ⟨_, f, hs, _⟩ | ⟨_, f, hd, _⟩ | ⟨f, _, hs, _⟩
    · exact fixed_base_lt hbase
    · exact fixed_base_lt hbase
    · obtain ⟨e, _, _, he, hk, _⟩ := hs; exact False.elim (fixed_no_proxyFence_kind he hk)
    · obtain ⟨e, _, _, he, hk, _⟩ := hd; exact False.elim (fixed_no_proxyFence_kind he hk)
    · obtain ⟨e, _, _, he, hk, _⟩ := hs; exact False.elim (fixed_no_proxyFence_kind he hk)
  · obtain ⟨_, _, release, _, _, _, _, _, hpf, _⟩ := hdir
    obtain ⟨_, _, _, _, hrel, _⟩ := hpf
    rw [fixed_no_proxyFence] at hrel
    cases hrel
  · obtain ⟨_, _, _, _, a, c, _, _, _, _, _, hxa, hac, hcy⟩ := hcomp
    have h1 : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x ≤
        fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) a := by
      rcases hxa with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (fixed_base_lt hb)
    have h2 := fixed_completionSW_lt hac
    have h3 : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) c ≤
        fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
      rcases hcy with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (fixed_base_lt hb)
    omega

theorem fixed_rf_lt {byte : PhysicalByte} {w r : Nat}
    (hrf : (fixedGraph p initial a0 a1 hpre profile).rf byte (.event w) r) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) r :=
  hrf.2.2.1

theorem fixed_co_lt {byte : PhysicalByte} {w1 w2 : Nat}
    (hco : (fixedGraph p initial a0 a1 hpre profile).co byte (.event w1) (.event w2)) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w1 <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w2 := by
  obtain ⟨_, _, _, _, h⟩ := hco
  exact h

private theorem fixed_observation_lt {x z : Nat}
    (ho : (fixedGraph p initial a0 a1 hpre profile).toByteGraph.Observation
      (fixedGraph p initial a0 a1 hpre profile).po x z) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) z := by
  induction ho with
  | direct _ hrf =>
    obtain ⟨b, h⟩ := hrf
    exact fixed_rf_lt h
  | throughRMW _ hrmw _ _ _ =>
    exact False.elim (fixed_no_rmw _ hrmw)

theorem fixed_cause_lt {byte : PhysicalByte} {x y : Nat}
    (hcause : (fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile) byte x y) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
  change (fixedGraph p initial a0 a1 hpre profile).wgmmaAwareCause
    (fixedWitness p initial a0 a1 hpre profile).barriers
    (fixedWitness p initial a0 a1 hpre profile).mbarriers byte x y at hcause
  rw [ExecutionGraph.wgmmaAwareCause_iff_without_completions _ _ _ fixed_no_mbarrier fixed_no_asyncWait] at hcause
  rcases hcause with hp | ⟨mid, ho, hp⟩
  · exact fixed_proxyPreservedBase_lt hp
  · exact Nat.lt_trans (fixed_observation_lt ho) (fixed_proxyPreservedBase_lt hp)

end RankMonotonicity

end Cutlass.Bug0007CtaReduce
