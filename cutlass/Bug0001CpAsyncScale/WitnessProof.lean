import cutlass.Bug0001CpAsyncScale.WitnessMemory

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

private theorem WitnessSetup.candidate_constraints (S : WitnessSetup) :
    CandidateConstraints (.single S.obs) S.witness := by
  have hcp := S.cpBarEvents
  have hsc : S.g.SCStructure := by
    have noSC : ∀ id, ¬ S.g.isSC id := by
      rintro id ⟨ev, he, _, hk⟩
      have hp := hcp id ev he
      simp [CpBarEvent, hk] at hp
    refine ⟨?_, fun _ _ h => False.elim h, fun x _ _ hx _ _ => False.elim (noSC x hx)⟩
    intro id hp
    have hempty : ∀ x y : Nat, ¬ Rel.TC (fun _ _ : Nat => False) x y := by
      intro x y h; induction h with | edge h => cases h | tail _ h _ => cases h
    exact hempty id id hp
  have hco_endpoints : ∀ byte a b, S.g.toByteGraph.co byte a b →
      S.g.toByteGraph.sourceExists byte a ∧ S.g.toByteGraph.sourceExists byte b := by
    intro byte a b hco
    rcases hco with ⟨w, v, rfl, rfl, hwb⟩ | ⟨t, hcp_t, ha, hlo, hhi, rfl, rfl⟩
    · exact ⟨⟨S.initial byte, rfl⟩, ⟨v, hwb⟩⟩
    · let i : Fin 4 := ⟨byte.offset - 4 * t.val, by omega⟩
      have hb : byte = ⟨3, 4 * t.val + i.val⟩ := by
        cases byte; dsimp only [i] at *; simp only at ha hlo hhi; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, by omega⟩
      rw [hb]; exact ⟨⟨_, S.writes_stSmem t i⟩, ⟨_, S.writes_cpStore t hcp_t i⟩⟩
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (CpBarEvents.no_placementRead S.g hcp)
      faultFree := ExecutionCandidate.complete_faultFree _ S.hcomp
      ownership := S.ownership
      programPoints := S.uniqueProgramPoints
      asyncIdentities := S.asyncIdentities
      asyncSlots := S.uniqueAsyncOrigins
      readsFromEndpoints := by
        intro byte src r hrf
        obtain ⟨hrb, hcases⟩ := hrf
        refine ⟨hrb, ?_⟩
        rcases hcases with ⟨_, rfl⟩ | ⟨t, ha, hlo, hhi, rfl⟩ | ⟨t, ha, hlo, hhi, rfl⟩
        · exact ⟨S.initial byte, rfl⟩
        · let i : Fin 4 := ⟨byte.offset - 4 * t.val, by omega⟩
          have hb : byte = ⟨3, 4 * t.val + i.val⟩ := by
            cases byte; dsimp only [i] at *; simp only at ha hlo hhi; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, by omega⟩
          rw [hb]; exact ⟨_, S.writes_latestSmem t i⟩
        · let i : Fin 4 := ⟨byte.offset - 4 * (peerTid t).val, by omega⟩
          have hb : byte = ⟨2, 4 * (peerTid t).val + i.val⟩ := by
            cases byte; dsimp only [i] at *; simp only at ha hlo hhi; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, by omega⟩
          rw [hb]; exact ⟨_, S.writes_stOut t i⟩
      coherenceEndpoints := hco_endpoints
      scStructure := hsc
      proxyFenceForms := fun id pt f hp => by
        change S.g.proxyFence? id = some (pt, f) at hp
        rw [CpBarEvents.no_proxyFence S.g hcp] at hp; cases hp
      fullBarrierArrivals := fun id _ _ h => by
        obtain ⟨_, _, _, rfl⟩ := S.barArr_cases h; simp [BarrierUse.validCount]
      fullBarrierReturns := fun id _ _ h => by
        obtain ⟨_, _, _, rfl⟩ := S.barRet_cases h; simp [BarrierUse.validCount]
      barriers := S.barriers_ok
      mbarriers := CpBarEvents.mbarriers S.g hcp
      mbarrierSerialization := ExecutionGraph.empty_mbarrier_serialization _
      bulkCompletion := CpBarEvents.bulk_completion S.g hcp
      copyMBarrierCompletion := CpBarEvents.copy_mbarrier_completion S.g hcp
      shuffles := CpBarEvents.shuffles S.g hcp geometry S.witness.shuffles
      mma := CpBarEvents.mma S.g hcp geometry S.witness.mma
      ldMatrix := CpBarEvents.ldMatrix S.g hcp geometry S.witness.ldMatrix
      wgmma := CpBarEvents.wgmma S.g hcp S.exec S.witness.wgmma S.witness.wgmmaControls (S.witness.cause (.single S.obs))
      memory := ?_ }
  intro _
  refine
    { sources := ?_
      values := ?_
      coherenceStructure := ?_
      coherenceComparability := ?_
      coherenceRaces := ?_
      coherence := ?_
      singleCopy := ?_
      rmw := ?_
      scPerLocation := ?_
      readBeforeWrite := ?_
      writeBeforeRead := ?_ }
  -- 1. ReadSourceLaw
  · intro r byte hrb _
    obtain ⟨v, hr⟩ := hrb
    rcases S.reads_cases r byte v hr with ⟨h4, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨t, i, _, hb, _⟩ | ⟨_, ⟨h01, _⟩ | ⟨t, i, hb, _⟩⟩
    · refine ⟨.initial, ⟨S.initial byte, rfl⟩, ⟨⟨v, hr⟩, Or.inl ⟨Or.inr (Or.inr h4), rfl⟩⟩, ?_⟩
      intro s hs; rcases hs.2 with ⟨_, rfl⟩ | ⟨_, h3, _⟩ | ⟨_, h2, _⟩ <;> first | rfl | omega
    · refine ⟨.initial, ⟨S.initial byte, rfl⟩, ⟨⟨v, hr⟩, Or.inl ⟨Or.inr (Or.inl h1), rfl⟩⟩, ?_⟩
      intro s hs; rcases hs.2 with ⟨_, rfl⟩ | ⟨_, h3, _⟩ | ⟨_, h2, _⟩ <;> first | rfl | omega
    · refine ⟨.initial, ⟨S.initial byte, rfl⟩, ⟨⟨v, hr⟩, Or.inl ⟨Or.inl h0, rfl⟩⟩, ?_⟩
      intro s hs; rcases hs.2 with ⟨_, rfl⟩ | ⟨_, h3, _⟩ | ⟨_, h2, _⟩ <;> first | rfl | omega
    · refine ⟨.event (wLatestSmemId S.isBuggy t), ?_,
        ⟨⟨v, hr⟩, Or.inr (Or.inl ⟨t, by simp [hb], by simp [hb], by simp [hb], rfl⟩)⟩, ?_⟩
      · rw [hb]; exact ⟨_, S.writes_latestSmem t i⟩
      · intro s hs; rcases hs.2 with ⟨h014, _⟩ | ⟨u, _, hlo, hhi, rfl⟩ | ⟨_, h2, _⟩
        · simp [hb] at h014
        · simp [hb] at hlo hhi; have : t = u := Fin.ext (by omega); subst this; rfl
        · simp [hb] at h2
    · refine ⟨.initial, ⟨S.initial byte, rfl⟩,
        ⟨⟨v, hr⟩, Or.inl ⟨by rcases h01 with h | h; exact Or.inl h; exact Or.inr (Or.inl h), rfl⟩⟩, ?_⟩
      intro s hs; rcases hs.2 with ⟨_, rfl⟩ | ⟨_, h3, _⟩ | ⟨_, h2, _⟩ <;> first | rfl | omega
    · refine ⟨.event (wStOutId S.isBuggy t), ?_,
        ⟨⟨v, hr⟩, Or.inr (Or.inr ⟨t, by simp [hb], by simp [hb], by simp [hb], rfl⟩)⟩, ?_⟩
      · rw [hb]; exact ⟨_, S.writes_stOut t i⟩
      · intro s hs; rcases hs.2 with ⟨h014, _⟩ | ⟨_, h3, _⟩ | ⟨u, _, hlo, hhi, rfl⟩
        · simp [hb] at h014
        · simp [hb] at h3
        · simp [hb] at hlo hhi
          have hpu : peerTid t = peerTid u := Fin.ext (by omega)
          have htu : t = u := by rw [← peerTid_involutive t, ← peerTid_involutive u, hpu]
          subst htu; rfl
  -- 2. ValueAgreement
  · intro r byte src v hr _ hrf
    rcases hrf.2 with ⟨ha, rfl⟩ | ⟨t, ha, hlo, hhi, rfl⟩ | ⟨t, ha, hlo, hhi, rfl⟩
    · rcases S.reads_cases r byte v hr with ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, hv⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, ⟨_, hv⟩ | ⟨_, _, hb, _⟩⟩
      · exact hv.symm
      · exact hv.symm
      · exact hv.symm
      · simp [hb] at ha
      · exact hv.symm
      · simp [hb] at ha
    · rcases S.reads_cases r byte v hr with ⟨h4, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, i, _, hb, hv⟩ | ⟨_, ⟨h01, _⟩ | ⟨_, _, hb, _⟩⟩
      · omega
      · omega
      · omega
      · have hoff : byte.offset = 4 * u.val + i.val := congrArg PhysicalByte.offset hb
        have htu : t = u := Fin.ext (by have := i.isLt; omega)
        subst htu; rw [hb, hv]; exact S.writes_latestSmem t i
      · omega
      · simp [hb] at ha
    · rcases S.reads_cases r byte v hr with ⟨h4, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, ⟨h01, _⟩ | ⟨u, i, hb, hv⟩⟩
      · omega
      · omega
      · omega
      · simp [hb] at ha
      · omega
      · have hoff : byte.offset = 4 * (peerTid u).val + i.val := congrArg PhysicalByte.offset hb
        have hpu : peerTid t = peerTid u := Fin.ext (by have := i.isLt; omega)
        have htu : t = u := by rw [← peerTid_involutive t, ← peerTid_involutive u, hpu]
        subst htu; rw [hb, hv]; exact S.writes_stOut t i
  -- 3. CoherenceStructure (irrefl, trans, endpoints, initialBefore)
  · refine ⟨?_, ?_, hco_endpoints, ?_⟩
    · intro byte s h
      rcases h with ⟨_, _, h1, h2, _⟩ | ⟨t, hcp_t, _, _, _, h1, h2⟩
      · rw [h2] at h1; cases h1
      · rw [h1] at h2; injection h2 with h2
        cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp_t <;>
          simp [wStSmemId, wCpStoreId, wThreadBase, hb] at h2
    · intro byte a b c hab hbc
      rcases hab with ⟨w1, _, rfl, rfl, _⟩ | ⟨t1, hcp1, _, _, _, rfl, rfl⟩
      · rcases hbc with ⟨_, _, _, hno, _⟩ | ⟨t2, hcp2, ha, hlo, hhi, _, rfl⟩
        · cases hno
        · let i : Fin 4 := ⟨byte.offset - 4 * t2.val, by omega⟩
          have hb : byte = ⟨3, 4 * t2.val + i.val⟩ := by
            cases byte; dsimp only [i] at *; simp only at ha hlo hhi; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, by omega⟩
          exact Or.inl ⟨wCpStoreId S.isBuggy t2, _, rfl, rfl, by rw [hb]; exact S.writes_cpStore t2 hcp2 i⟩
      · rcases hbc with ⟨_, _, _, hno, _⟩ | ⟨t2, hcp2, _, _, _, heq, _⟩
        · cases hno
        · injection heq with heq
          exfalso
          cases hb : S.isBuggy <;> fin_cases t1 <;> fin_cases t2 <;>
            simp [hasCp, hb] at hcp1 hcp2 <;> simp [wCpStoreId, wStSmemId, wThreadBase, hb] at heq
    · intro byte w v hw
      exact Or.inl ⟨w, v, rfl, rfl, hw⟩
  -- 4. CoherenceComparability
  · intro byte a b va vb hne hwa hwb _
    rcases S.writes_cases a byte va hwa with ⟨t1, i1, rfl, hb1, _⟩ | ⟨t1, hcp1, i1, rfl, hb1, _⟩ | ⟨t1, i1, rfl, hb1, _⟩
    · rcases S.writes_cases b byte vb hwb with ⟨t2, i2, rfl, hb2, _⟩ | ⟨t2, hcp2, i2, rfl, hb2, _⟩ | ⟨_, _, _, hb2, _⟩
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this; exact absurd rfl hne
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this
        exact Or.inl (Or.inr ⟨t1, hcp2, by simp [hb1], by simp [hb1], by simp [hb1], rfl, rfl⟩)
      · rw [hb1] at hb2; cases hb2
    · rcases S.writes_cases b byte vb hwb with ⟨t2, i2, rfl, hb2, _⟩ | ⟨t2, _, i2, rfl, hb2, _⟩ | ⟨_, _, _, hb2, _⟩
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this
        exact Or.inr (Or.inr ⟨t1, hcp1, by simp [hb1], by simp [hb1], by simp [hb1], rfl, rfl⟩)
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this; exact absurd rfl hne
      · rw [hb1] at hb2; cases hb2
    · rcases S.writes_cases b byte vb hwb with ⟨_, _, _, hb2, _⟩ | ⟨_, _, _, _, hb2, _⟩ | ⟨t2, i2, rfl, hb2, _⟩
      · rw [hb1] at hb2; cases hb2
      · rw [hb1] at hb2; cases hb2
      · have hoff : 4 * (peerTid t1).val + i1.val = 4 * (peerTid t2).val + i2.val :=
          congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have hpu : peerTid t1 = peerTid t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        have : t1 = t2 := by rw [← peerTid_involutive t1, ← peerTid_involutive t2, hpu]
        subst this; exact absurd rfl hne
  -- 5. CoherenceRaceFreedom
  · intro byte a b hrace
    obtain ⟨_, hnc1, hnc2, _⟩ := hrace
    constructor
    · intro hco
      rcases hco with ⟨_, _, _, hno, _⟩ | ⟨t, hcp_t, ha, hlo, hhi, h1, h2⟩
      · cases hno
      · injection h1 with h1; injection h2 with h2; subst h1; subst h2
        let i : Fin 4 := ⟨byte.offset - 4 * t.val, by omega⟩
        have hb : byte = ⟨3, 4 * t.val + i.val⟩ := by
          cases byte; dsimp only [i] at *; simp only at ha hlo hhi; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, by omega⟩
        exact hnc1 (by rw [hb]; exact S.cause_stSmem_to_cpStore t hcp_t i)
    · intro hco
      rcases hco with ⟨_, _, _, hno, _⟩ | ⟨t, hcp_t, ha, hlo, hhi, h1, h2⟩
      · cases hno
      · injection h1 with h1; injection h2 with h2; subst h1; subst h2
        let i : Fin 4 := ⟨byte.offset - 4 * t.val, by omega⟩
        have hb : byte = ⟨3, 4 * t.val + i.val⟩ := by
          cases byte; dsimp only [i] at *; simp only at ha hlo hhi; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, by omega⟩
        exact hnc2 (by rw [hb]; exact S.cause_stSmem_to_cpStore t hcp_t i)
  -- 6. CoherenceAxiom
  · intro a b byte va vb hwa hwb hc
    have hlt := S.cause_rank byte a b hc
    rcases S.writes_cases a byte va hwa with ⟨t1, i1, rfl, hb1, _⟩ | ⟨t1, hcp1, i1, rfl, hb1, _⟩ | ⟨t1, i1, rfl, hb1, _⟩
    · rcases S.writes_cases b byte vb hwb with ⟨t2, i2, rfl, hb2, _⟩ | ⟨t2, hcp2, i2, rfl, hb2, _⟩ | ⟨_, _, _, hb2, _⟩
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this; omega
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this
        exact Or.inr ⟨t1, hcp2, by simp [hb1], by simp [hb1], by simp [hb1], rfl, rfl⟩
      · rw [hb1] at hb2; cases hb2
    · rcases S.writes_cases b byte vb hwb with ⟨t2, i2, rfl, hb2, _⟩ | ⟨t2, _, i2, rfl, hb2, _⟩ | ⟨_, _, _, hb2, _⟩
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this
        have hgt : evRank S.isBuggy (wStSmemId S.isBuggy t1) < evRank S.isBuggy (wCpStoreId S.isBuggy t1) := by
          cases hb : S.isBuggy <;> fin_cases t1 <;> simp [hasCp, hb] at hcp1 <;> decide
        omega
      · have hoff : 4 * t1.val + i1.val = 4 * t2.val + i2.val := congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have : t1 = t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        subst this; omega
      · rw [hb1] at hb2; cases hb2
    · rcases S.writes_cases b byte vb hwb with ⟨_, _, _, hb2, _⟩ | ⟨_, _, _, _, hb2, _⟩ | ⟨t2, i2, rfl, hb2, _⟩
      · rw [hb1] at hb2; cases hb2
      · rw [hb1] at hb2; cases hb2
      · have hoff : 4 * (peerTid t1).val + i1.val = 4 * (peerTid t2).val + i2.val :=
          congrArg PhysicalByte.offset (hb1.symm.trans hb2)
        have hpu : peerTid t1 = peerTid t2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
        have : t1 = t2 := by rw [← peerTid_involutive t1, ← peerTid_involutive t2, hpu]
        subst this; omega
  -- 7. SingleCopyAtomicity (`fr` is empty)
  · intro r w _ c s _ _ _ _ hco hrf
    exact S.fr_empty c r w ⟨s, hrf, hco⟩
  -- 8. RMWAtomicity (`fr` is empty)
  · intro a w _ c s _ _ _ _ _ _ hco hrf
    exact S.fr_empty c a w ⟨s, hrf, hco⟩
  -- 9. SCPerLocation (`po ∪ com` strictly increases `evRank`)
  · intro slice _ id hpath
    apply Nat.lt_irrefl (evRank S.isBuggy id)
    apply Rel.tc_of_transitive (r := fun x y : Nat => evRank S.isBuggy x < evRank S.isBuggy y)
      (fun {_ _ _} h k => Nat.lt_trans h k)
    apply Rel.tc_mono (s := fun x y : Nat => evRank S.isBuggy x < evRank S.isBuggy y) _ hpath
    rintro x y ⟨_, h, _⟩
    rcases h with hpo | ⟨_, byte, hc⟩
    · exact S.po_rank x y hpo
    · rcases hc with hr | hco | hf
      · exact S.rf_rank byte x y hr
      · exact S.co_rank byte x y hco
      · exact False.elim (S.fr_empty byte x y hf.2)
  -- 10. CausalityReadBeforeWrite
  · intro r w byte _ _ hc hrf
    have h1 := S.cause_rank byte r w hc
    have h2 := S.rf_rank byte w r hrf
    omega
  -- 11. CausalityWriteBeforeRead (`fr` is empty)
  · intro w r byte s _ _ _ _ hco hrf
    exact S.fr_empty byte r w ⟨s, hrf, hco⟩

private theorem threadCoord_eq_coord (c : ThreadCoord geometry) :
    c = coord ⟨c.2.x.val, c.2.x.isLt⟩ := by
  rcases c with ⟨⟨bx, by_, bz⟩, ⟨tx, ty, tz⟩⟩
  simp only [coord]
  congr 1
  · congr 1
    · apply Fin.ext; have := bx.isLt; simp [geometry] at this; omega
    · apply Fin.ext; have := by_.isLt; simp [geometry] at this; omega
    · apply Fin.ext; have := bz.isLt; simp [geometry] at this; omega
  · congr 1
    · apply Fin.ext; have := ty.isLt; simp [geometry] at this; omega
    · apply Fin.ext; have := tz.isLt; simp [geometry] at this; omega

/-- Joint non-vacuity of `fixedKernel` (`BUG-0001` after PR `#3816`): for every valid
parameter tuple `p`, total initial memory `initial`, inputs `s0`, `prevSmem`, and machine
profile, there exists a `Complete`, `Consistent` observed execution satisfying `Post`. -/
theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory)
    (s0 prevSmem : Fin 4 → Word32) (hpre : Pre p initial s0 prevSmem) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      e.execution.Complete ∧ Consistent e ∧ Post s0 prevSmem e.observe := by
  let exec : ExecutionCandidate (fixedKernel p profile initial) :=
    ⟨fun c => witnessOracle false ⟨c.2.x.val, c.2.x.isLt⟩
        (prevSmem ⟨c.2.x.val, c.2.x.isLt⟩)
        (integerBytes 4 (s0 ⟨c.2.x.val, c.2.x.isLt⟩))
        (finalSmemVal false s0 prevSmem (peerTid ⟨c.2.x.val, c.2.x.isLt⟩)),
      fun _ => 35⟩
  have hrun : ∀ t : Tid,
      (MachineState.run fixedProgram geometry (coord t) profile (memory p) (exec.oracle (coord t)) 35).status = .exited ∧
      exec.threadEvents (coord t) = witnessThreadEvents p hpre.noWrap false s0 prevSmem t := by
    intro t
    have hfwd := fixed_run_forward p profile hpre.noWrap hpre.aligned hpre.disjoint t (exec.oracle (coord t))
      (prevSmem t) (integerBytes 4 (s0 t)) (finalSmemVal false s0 prevSmem (peerTid t))
      (by simp [exec, coord, witnessOracle])
      (fun ht => by simp [exec, coord, witnessOracle, hasCp, ht])
      (by by_cases ht : t.val < 2 <;> simp [exec, coord, witnessOracle, hasCp, ht])
    exact ⟨hfwd.1, by simpa [ExecutionCandidate.threadEvents, ExecutionCandidate.finalState, fixedKernel, exec, witnessThreadEvents] using hfwd.2⟩
  have hcomp : exec.Complete := by
    intro c
    rw [threadCoord_eq_coord c]
    exact (hrun ⟨c.2.x.val, c.2.x.isLt⟩).1
  let S : WitnessSetup :=
    ⟨fixedProgram, p, profile, initial, s0, prevSmem, false, hpre, exec, hcomp, fun t => (hrun t).2⟩
  have hcons : Consistent S.obs :=
    ⟨fixed_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩
  have hpost : Post s0 prevSmem S.obs.observe :=
    fixed_universal_correctness p initial s0 prevSmem hpre profile S.obs hcons hcomp
  exact ⟨S.obs, hcomp, hcons, hpost⟩

private def ceS0 : Fin 4 → Word32 := ![1, 2, 99, 100]
private def cePrevSmem : Fin 4 → Word32 := ![0, 0, 10, 20]

/-- Counterexample refuting `buggyKernel` (`BUG-0001` before PR `#3816`): when all 4 threads
unconditionally issue `cp.async`, threads 2 and 3 overwrite `smem[2..3]` with `stage0[2..3]`
(`99, 100`) instead of preserving `prevSmem[2..3]` (`10, 20`), violating `Post`. -/
theorem buggy_counterexample (profile : MachineProfile) :
    ∃ (p : Params) (initial : InitialMemory) (s0 prevSmem : Fin 4 → Word32)
      (e : ObservedExecution (buggyKernel p profile initial)),
      Pre p initial s0 prevSmem ∧ e.execution.Complete ∧ Consistent e ∧ ¬ Post s0 prevSmem e.observe := by
  let p := demoParams
  let initial := initialFor p ceS0 cePrevSmem (fun _ => .bits 0)
  have hpre : Pre p initial ceS0 cePrevSmem := demo_pre ceS0 cePrevSmem (fun _ => .bits 0)
  let exec : ExecutionCandidate (buggyKernel p profile initial) :=
    ⟨fun c => witnessOracle true ⟨c.2.x.val, c.2.x.isLt⟩
        (cePrevSmem ⟨c.2.x.val, c.2.x.isLt⟩)
        (integerBytes 4 (ceS0 ⟨c.2.x.val, c.2.x.isLt⟩))
        (finalSmemVal true ceS0 cePrevSmem (peerTid ⟨c.2.x.val, c.2.x.isLt⟩)),
      fun _ => 25⟩
  have hrun : ∀ t : Tid,
      (MachineState.run buggyProgram geometry (coord t) profile (memory p) (exec.oracle (coord t)) 25).status = .exited ∧
      exec.threadEvents (coord t) = witnessThreadEvents p hpre.noWrap true ceS0 cePrevSmem t := by
    intro t
    have hfwd := buggy_run_forward p profile hpre.noWrap hpre.aligned hpre.disjoint t (exec.oracle (coord t))
      (cePrevSmem t) (integerBytes 4 (ceS0 t)) (finalSmemVal true ceS0 cePrevSmem (peerTid t))
      (by simp [exec, coord, witnessOracle])
      (by simp [exec, coord, witnessOracle, hasCp])
      (by simp [exec, coord, witnessOracle, hasCp])
    exact ⟨hfwd.1, by simpa [ExecutionCandidate.threadEvents, ExecutionCandidate.finalState, buggyKernel, exec, witnessThreadEvents] using hfwd.2⟩
  have hcomp : exec.Complete := by
    intro c
    rw [threadCoord_eq_coord c]
    exact (hrun ⟨c.2.x.val, c.2.x.isLt⟩).1
  let S : WitnessSetup :=
    ⟨buggyProgram, p, profile, initial, ceS0, cePrevSmem, true, hpre, exec, hcomp, fun t => (hrun t).2⟩
  have hcons : Consistent S.obs :=
    ⟨buggy_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩
  have hnotPost : ¬ Post ceS0 cePrevSmem S.obs.observe := by
    intro hpost
    have h20 := hpost ⟨2, by decide⟩ ⟨0, by decide⟩
    have hlay : (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base .out + 8)⟩ = some ⟨2, 8⟩ :=
      memory_global_buffer p hpre.noWrap hpre.disjoint .out 8 (by decide)
    have hobs := S.obs.observe_allocated geometry.launch.device (BitVec.ofNat 64 (p.base .out + 8)) ⟨2, 8⟩ hlay
    have heq : S.obsMem ⟨2, 8⟩ = integerBytes 4 (expectedOut ceS0 cePrevSmem ⟨2, by decide⟩) ⟨0, by decide⟩ :=
      hobs.symm.trans h20
    have hne : S.obsMem ⟨2, 8⟩ ≠ integerBytes 4 (expectedOut ceS0 cePrevSmem ⟨2, by decide⟩) ⟨0, by decide⟩ := by
      have h1 : S.obsMem ⟨2, 8⟩ = integerBytes 4 (ceS0 ⟨2, by decide⟩) ⟨0, by decide⟩ := by
        simp [S, WitnessSetup.obsMem, witnessObsMem, finalSmemVal, hasCp]
      rw [h1]
      intro hbad
      simp [integerBytes, bitBytes, ceS0, cePrevSmem, expectedOut] at hbad
    exact hne heq
  exact ⟨p, initial, ceS0, cePrevSmem, S.obs, hpre, hcomp, hcons, hnotPost⟩

#print axioms fixed_joint_nonvacuity
#print axioms buggy_counterexample

end Cutlass.Bug0001CpAsyncScale
