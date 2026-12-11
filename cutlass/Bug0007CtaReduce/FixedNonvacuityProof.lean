import cutlass.Bug0007CtaReduce.FixedNonvacuityMemory

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 400000
set_option maxRecDepth 32768

section WitnessMemoryAxioms
variable {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile}

open Classical in
private theorem fixed_rf_total :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.ReadSourceLaw
      (fixedGraph p initial a0 a1 hpre profile).po
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  let g := fixedGraph p initial a0 a1 hpre profile
  let base := fixedBaseGraph p initial a0 a1 hpre profile
  intro r byte hread _
  obtain ⟨vr, hrv⟩ := hread
  let elig : List Nat := (List.range base.events.length).filter
    (fun w => decide ((∃ vw, base.toByteGraph.writes w byte vw) ∧ fIdRank base w < fIdRank base r))
  by_cases hemp : elig = []
  · refine ⟨.initial, ⟨base.initial byte, rfl⟩, ⟨⟨vr, hrv⟩, ⟨base.initial byte, rfl⟩, ?_⟩, ?_⟩
    · intro w vw hww
      have hbd : w < base.events.length := by
        obtain ⟨op, hop, _⟩ := hww
        simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
        cases he : (fixedBaseGraph p initial a0 a1 hpre profile).event? w with
        | none => simp [base, he] at hop
        | some _ => exact (List.getElem?_eq_some_iff.mp he).1
      by_contra hnot
      have hnot' : ¬(fIdRank base r < fIdRank base w) := hnot
      have hlt : fIdRank base w < fIdRank base r := by
        by_cases heq : fIdRank base w = fIdRank base r
        · exact False.elim (fixed_read_write_rank_ne (fixed_reads_cases hrv) (fixed_writes_cases hww) heq)
        · omega
      have hmem : w ∈ elig := by
        simp only [elig, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hbd, ⟨vw, hww⟩, hlt⟩
      rw [hemp] at hmem; cases hmem
    · intro s hs
      cases s with
      | initial => rfl
      | event w =>
        obtain ⟨vw, hww⟩ := hs.2.1
        have hbd : w < base.events.length := by
          obtain ⟨op, hop, _⟩ := hww
          simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
          cases he : (fixedBaseGraph p initial a0 a1 hpre profile).event? w with
          | none => simp [base, he] at hop
          | some _ => exact (List.getElem?_eq_some_iff.mp he).1
        have hmem : w ∈ elig := by
          simp only [elig, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hbd, ⟨vw, hww⟩, hs.2.2.1⟩
        rw [hemp] at hmem; cases hmem
  · have hmax_all : ∀ l : List Nat, l ≠ [] →
        ∃ w ∈ l, ∀ w' ∈ l, fIdRank base w' ≤ fIdRank base w := by
      intro l hl
      induction l with
      | nil => contradiction
      | cons a tl ih =>
        cases tl with
        | nil => exact ⟨a, List.mem_cons_self, fun _ h => by simp at h; subst h; omega⟩
        | cons _ _ =>
          obtain ⟨m, hm1, hm2⟩ := ih (by simp)
          by_cases hcmp : fIdRank base a ≤ fIdRank base m
          · exact ⟨m, List.mem_cons_of_mem _ hm1, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact hcmp
              · exact hm2 x hxt⟩
          · refine ⟨a, List.mem_cons_self, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hxt
            · omega
            · have := hm2 x hxt; omega
    obtain ⟨w, hw_mem, hw_max⟩ := hmax_all elig hemp
    simp only [elig, List.mem_filter, List.mem_range, decide_eq_true_eq] at hw_mem
    obtain ⟨_, ⟨vw, hww⟩, hlt⟩ := hw_mem
    have hrf : g.rf byte (.event w) r := by
      refine ⟨⟨vr, hrv⟩, ⟨vw, hww⟩, hlt, ?_⟩
      intro w' vw' hww' hlt'
      have hbd : w' < base.events.length := by
        obtain ⟨op, hop, _⟩ := hww'
        simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
        cases he : (fixedBaseGraph p initial a0 a1 hpre profile).event? w' with
        | none => simp [base, he] at hop
        | some _ => exact (List.getElem?_eq_some_iff.mp he).1
      exact hw_max w' (by
        simp only [elig, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨hbd, ⟨vw', hww'⟩, hlt'⟩)
    refine ⟨.event w, ⟨vw, hww⟩, hrf, ?_⟩
    intro s hs
    cases s with
    | initial =>
      have hcontra : fIdRank base r < fIdRank base w := hs.2.2 w vw hww
      omega
    | event w' =>
      obtain ⟨vw', hww'⟩ := hs.2.1
      have hbd' : w' < base.events.length := by
        obtain ⟨op, hop, _⟩ := hww'
        simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
        cases he : (fixedBaseGraph p initial a0 a1 hpre profile).event? w' with
        | none => simp [base, he] at hop
        | some _ => exact (List.getElem?_eq_some_iff.mp he).1
      have hle1 : fIdRank base w' ≤ fIdRank base w :=
        hw_max w' (by
          simp only [elig, List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨hbd', ⟨vw', hww'⟩, hs.2.2.1⟩)
      have hle2 : fIdRank base w ≤ fIdRank base w' :=
        hs.2.2.2 w vw hww hlt
      have heq_rk : fIdRank base w' = fIdRank base w := by omega
      by_contra hne
      have hneq_id : w' ≠ w := fun h => hne (congrArg WriteSource.event h)
      exact (fixed_same_byte_writes_info hww' hww hneq_id).1 heq_rk

private theorem fixed_base_sourceValue_iff {b : PhysicalByte} {s : WriteSource} {v : SymbolicByte} :
    (fixedBaseGraph p initial a0 a1 hpre profile).toByteGraph.sourceValue b s v ↔
      (fixedGraph p initial a0 a1 hpre profile).toByteGraph.sourceValue b s v := by
  cases s <;> rfl

private theorem fixed_valueAgreement :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.ValueAgreement
      (fixedGraph p initial a0 a1 hpre profile).po
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  let g := fixedGraph p initial a0 a1 hpre profile
  let base := fixedBaseGraph p initial a0 a1 hpre profile
  intro r byte s vr hr _ hrf
  rcases fixed_reads_cases hr with
    ⟨tr, sl, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ |
    ⟨tr, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ | ⟨tr, i, rfl, rfl, hrk⟩ |
    ⟨tr, i, rfl, rfl, hrk⟩ | ⟨site, hsite, rfl, rfl, hrk⟩
  · -- param
    cases s with
    | initial =>
      simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, g, fixedGraph, fixedWitness,
        ConsistencyWitness.graph, ObservedExecution.toGraph, fixedObserved, fixedKernel, memory]
      exact hpre.parameterBytes sl i
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      rcases fixed_writes_cases hww with
        ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
  · -- in0
    cases s with
    | initial =>
      simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, g, fixedGraph, fixedWitness,
        ConsistencyWitness.graph, ObservedExecution.toGraph, fixedObserved, fixedKernel, memory]
      exact hpre.input0 tr i
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      rcases fixed_writes_cases hww with
        ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
  · -- R0 ld.shared scratch[1] (`⟨5, 4 + i⟩`)
    obtain ⟨w0, _, hw0, hrkw0⟩ := fixed_exists_shared_write0 (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) ⟨32, by decide⟩ (by decide)
    obtain ⟨w1, _, hw1, hrkw1⟩ := fixed_exists_shared_write1 (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) ⟨32, by decide⟩ (by decide)
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w0 _ (hw0 i)
      rw [hrkw0] at hcontra
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := fixed_base_sourceValue_iff.mp hww
      rcases fixed_writes_cases hww with
        ⟨tw, iw, hlw, _, hb, hv, _⟩ | ⟨_, _, _, hb, _⟩ |
        ⟨tw, iw, hlw, _, hb, hv, hrkw⟩ | ⟨_, _, _, hb, _⟩
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw32 : ¬(tw.val < 32) := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          have hlt := tw.isLt; have := iw.isLt; have := i.isLt
          split_ifs at hb <;> omega
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        have hwarp : tidWarp tw = ⟨1, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          have hlt := tw.isLt; apply Fin.ext; simp [tidWarp]; omega
        have hlane : tidLane tw = ⟨0, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          apply Fin.ext; simp [tidLane, hm]
        simpa [hwarp, hlane, hv] using hww'
      · simp at hb
      · have hlt := hrf.2.2.1
        rw [hrkw] at hlt
        split_ifs at hrk <;> omega
      · simp at hb
  · -- R0 ld.shared scratch[0] (`⟨5, i⟩`)
    obtain ⟨w0, _, hw0, hrkw0⟩ := fixed_exists_shared_write0 (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) ⟨0, by decide⟩ (by decide)
    have hw0' : ∀ j : Fin 4, g.toByteGraph.writes w0 ⟨5, j.val⟩ (realBytes .f32 (fStage5 a0 ⟨0, by decide⟩ ⟨0, by decide⟩) j) := fun j =>
      by simpa [tidWarp, tidLane] using hw0 j
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w0 _ (hw0' i)
      rw [hrkw0] at hcontra
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := fixed_base_sourceValue_iff.mp hww
      rcases fixed_writes_cases hww with
        ⟨tw, iw, hlw, _, hb, hv, _⟩ | ⟨_, _, _, hb, _⟩ |
        ⟨tw, iw, hlw, _, hb, hv, hrkw⟩ | ⟨_, _, _, hb, _⟩
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw0 : tw.val < 32 := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          have hlt := tw.isLt; have := iw.isLt; have := i.isLt
          split_ifs at hb <;> omega
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        have hwarp : tidWarp tw = ⟨0, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          apply Fin.ext; simp [tidWarp]; omega
        have hlane : tidLane tw = ⟨0, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          apply Fin.ext; simp [tidLane, hm]
        simpa [hwarp, hlane, hv] using hww'
      · simp at hb
      · have hlt := hrf.2.2.1
        rw [hrkw] at hlt
        split_ifs at hrk <;> omega
      · simp at hb
  · -- in1
    cases s with
    | initial =>
      simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, g, fixedGraph, fixedWitness,
        ConsistencyWitness.graph, ObservedExecution.toGraph, fixedObserved, fixedKernel, memory]
      exact hpre.input1 tr i
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      rcases fixed_writes_cases hww with
        ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
  · -- R1 ld.shared scratch[1] (`⟨5, 4 + i⟩`)
    obtain ⟨w1, _, hw1, hrkw1⟩ := fixed_exists_shared_write1 (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) ⟨32, by decide⟩ (by decide)
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w1 _ (hw1 i)
      rw [hrkw1] at hcontra
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := fixed_base_sourceValue_iff.mp hww
      have hmax1 := hrf.2.2.2 w1 _ (hw1 i)
      rcases fixed_writes_cases hww with
        ⟨_, _, _, _, _, _, hrkw⟩ | ⟨_, _, _, hb, _⟩ | ⟨tw, iw, hlw, _, hb, hv, _⟩ | ⟨_, _, _, hb, _⟩
      · have hrlt : fIdRank base w1 < fIdRank base r := by
          rw [hrkw1]; split_ifs at hrk <;> omega
        have := hmax1 hrlt
        omega
      · simp at hb
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw32 : ¬(tw.val < 32) := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          have hlt := tw.isLt; have := iw.isLt; have := i.isLt
          split_ifs at hb <;> omega
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        have hwarp : tidWarp tw = ⟨1, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          have hlt := tw.isLt; apply Fin.ext; simp [tidWarp]; omega
        have hlane : tidLane tw = ⟨0, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          apply Fin.ext; simp [tidLane, hm]
        simpa [hwarp, hlane, hv] using hww'
      · simp at hb
  · -- R1 ld.shared scratch[0] (`⟨5, i⟩`)
    obtain ⟨w1, _, hw1, hrkw1⟩ := fixed_exists_shared_write1 (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) ⟨0, by decide⟩ (by decide)
    have hw1' : ∀ j : Fin 4, g.toByteGraph.writes w1 ⟨5, j.val⟩ (realBytes .f32 (fStage5 a1 ⟨0, by decide⟩ ⟨0, by decide⟩) j) := fun j =>
      by simpa [tidWarp, tidLane] using hw1 j
    cases s with
    | initial =>
      have hcontra := hrf.2.2 w1 _ (hw1' i)
      rw [hrkw1] at hcontra
      split_ifs at hrk <;> omega
    | event w =>
      obtain ⟨vw, hww⟩ := hrf.2.1
      have hww' := fixed_base_sourceValue_iff.mp hww
      have hmax1 := hrf.2.2.2 w1 _ (hw1' i)
      rcases fixed_writes_cases hww with
        ⟨_, _, _, _, _, _, hrkw⟩ | ⟨_, _, _, hb, _⟩ | ⟨tw, iw, hlw, _, hb, hv, _⟩ | ⟨_, _, _, hb, _⟩
      · have hrlt : fIdRank base w1 < fIdRank base r := by
          rw [hrkw1]; split_ifs at hrk <;> omega
        have := hmax1 hrlt
        omega
      · simp at hb
      · simp only [PhysicalByte.mk.injEq, true_and] at hb
        have htw0 : tw.val < 32 := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          have hlt := tw.isLt; have := iw.isLt; have := i.isLt
          split_ifs at hb <;> omega
        have hiw : iw = i := Fin.ext (by have := iw.isLt; have := i.isLt; split_ifs at hb <;> omega)
        subst iw
        have hwarp : tidWarp tw = ⟨0, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          apply Fin.ext; simp [tidWarp]; omega
        have hlane : tidLane tw = ⟨0, by decide⟩ := by
          have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
          apply Fin.ext; simp [tidLane, hm]
        simpa [hwarp, hlane, hv] using hww'
      · simp at hb
  · -- observer
    simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsite
    rcases hsite with ⟨b, o, rfl⟩
    fin_cases b
    · -- in0
      cases s with
      | initial =>
        simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, g, fixedGraph, fixedWitness,
          ConsistencyWitness.graph, ObservedExecution.toGraph, fixedObserved, fixedKernel, memory,
          fixedObservedMem]
        rfl
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        rcases fixed_writes_cases hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
    · -- in1
      cases s with
      | initial =>
        simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, g, fixedGraph, fixedWitness,
          ConsistencyWitness.graph, ObservedExecution.toGraph, fixedObserved, fixedKernel, memory,
          fixedObservedMem]
        rfl
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        rcases fixed_writes_cases hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;> simp at hb
    · -- out0
      let tw : Tid := ⟨o.val / 4, by have := o.isLt; omega⟩
      let iw : Fin 4 := ⟨o.val % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨w0, hw0, hrkw0⟩ := fixed_exists_global_out0_write (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) tw
      have hbyte : (⟨2, 4 * tw.val + iw.val⟩ : PhysicalByte) = ⟨2, o.val⟩ := by
        simp only [PhysicalByte.mk.injEq, true_and, tw, iw]; omega
      cases s with
      | initial =>
        have hcontra := hrf.2.2 w0 _ (by rw [← hbyte]; exact hw0 iw)
        rw [hrkw0, hrk] at hcontra
        split_ifs at hcontra <;> omega
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        have hww' := fixed_base_sourceValue_iff.mp hww
        rcases fixed_writes_cases hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨tw', iw', _, hb, hv, _⟩ |
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩
        · simp at hb
        · have ho := o.isLt
          have heq := hb.symm
          simp only [PhysicalByte.mk.injEq, true_and] at heq
          have hiw : iw' = ⟨o.val % 4, Nat.mod_lt _ (by decide)⟩ :=
            Fin.ext (by simp only; have := iw'.isLt; omega)
          subst hiw
          rw [hv] at hww'
          simp only [fixedObservedMem, ho, ↓reduceIte]
          exact hww'
        · simp at hb
        · simp at hb
    · -- out1
      let tw : Tid := ⟨o.val / 4, by have := o.isLt; omega⟩
      let iw : Fin 4 := ⟨o.val % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨w1, hw1, hrkw1⟩ := fixed_exists_global_out1_write (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) tw
      have hbyte : (⟨3, 4 * tw.val + iw.val⟩ : PhysicalByte) = ⟨3, o.val⟩ := by
        simp only [PhysicalByte.mk.injEq, true_and, tw, iw]; omega
      cases s with
      | initial =>
        have hcontra := hrf.2.2 w1 _ (by rw [← hbyte]; exact hw1 iw)
        rw [hrkw1, hrk] at hcontra
        split_ifs at hcontra <;> omega
      | event w =>
        obtain ⟨vw, hww⟩ := hrf.2.1
        have hww' := fixed_base_sourceValue_iff.mp hww
        rcases fixed_writes_cases hww with
          ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ |
          ⟨_, _, _, _, hb, _⟩ | ⟨tw', iw', _, hb, hv, _⟩
        · simp at hb
        · simp at hb
        · simp at hb
        · have ho := o.isLt
          have heq := hb.symm
          simp only [PhysicalByte.mk.injEq, true_and] at heq
          have hiw : iw' = ⟨o.val % 4, Nat.mod_lt _ (by decide)⟩ :=
            Fin.ext (by simp only; have := iw'.isLt; omega)
          subst hiw
          rw [hv] at hww'
          simp only [fixedObservedMem, ho, ↓reduceIte]
          exact hww'

private theorem fixed_coherenceStructure :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.CoherenceStructure := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b s hco
    rcases hco with ⟨_, _, _, _, hlt⟩
    cases s with
    | initial => exact hlt
    | event w => omega
  · intro b s1 s2 s3 h12 h23
    rcases h12 with ⟨v1, v2, hs1, hs2, hlt12⟩
    rcases h23 with ⟨_, v3, _, hs3, hlt23⟩
    refine ⟨v1, v3, hs1, hs3, ?_⟩
    cases s1 <;> cases s2 <;> cases s3 <;> try contradiction
    · trivial
    · omega
  · intro b s t hco
    rcases hco with ⟨v1, v2, hs1, hs2, _⟩
    exact ⟨⟨v1, fixed_base_sourceValue_iff.mp hs1⟩, ⟨v2, fixed_base_sourceValue_iff.mp hs2⟩⟩
  · intro b w v hw
    refine ⟨(fixedBaseGraph p initial a0 a1 hpre profile).initial b, v, rfl, fixed_base_sourceValue_iff.mpr hw, trivial⟩

private theorem fixed_coherenceComparability :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.CoherenceComparability
      (fixedGraph p initial a0 a1 hpre profile).po := by
  intro b x y vx vy hne hx hy _
  obtain ⟨hrk, _⟩ := fixed_same_byte_writes_info hx hy hne
  by_cases hlt : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y
  · exact Or.inl ⟨vx, vy, fixed_base_sourceValue_iff.mpr hx, fixed_base_sourceValue_iff.mpr hy, hlt⟩
  · exact Or.inr ⟨vy, vx, fixed_base_sourceValue_iff.mpr hy, fixed_base_sourceValue_iff.mpr hx, by omega⟩

private theorem fixed_coherenceRaces :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.CoherenceRaceFreedom
      (fixedGraph p initial a0 a1 hpre profile).po
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  intro b x y hrace
  refine ⟨?_, ?_⟩ <;> intro hco
  · rcases hco with ⟨vx, vy, hsx, hsy, _⟩
    obtain ⟨_, hca⟩ := fixed_same_byte_writes_info
      (fixed_base_sourceValue_iff.mp hsx) (fixed_base_sourceValue_iff.mp hsy) hrace.1.1
    rcases hca with hc | hc
    · exact hrace.2.1 hc
    · exact hrace.2.2.1 hc
  · rcases hco with ⟨vy, vx, hsy, hsx, _⟩
    obtain ⟨_, hca⟩ := fixed_same_byte_writes_info
      (fixed_base_sourceValue_iff.mp hsx) (fixed_base_sourceValue_iff.mp hsy) hrace.1.1
    rcases hca with hc | hc
    · exact hrace.2.1 hc
    · exact hrace.2.2.1 hc

private theorem fixed_coherenceAxiom :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.CoherenceAxiom
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  intro x y b v w hx hy hcause
  exact ⟨v, w, fixed_base_sourceValue_iff.mpr hx, fixed_base_sourceValue_iff.mpr hy, fixed_cause_lt hcause⟩

private theorem fixed_singleCopy :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.SingleCopyAtomicity
      (fixedGraph p initial a0 a1 hpre profile).po := by
  intro r w b c s _ hwb hwc hrfb hcoc hrfc
  cases s with
  | initial =>
    have hcontra := hrfc.2.2 w hwc.choose hwc.choose_spec
    have hlt := fixed_rf_lt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) hrfb
    omega
  | event w' =>
    have hlt1 := fixed_co_lt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) hcoc
    have hlt2 := fixed_rf_lt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) hrfb
    have hle := hrfc.2.2.2 w hwc.choose hwc.choose_spec hlt2
    omega

private theorem fixed_rmwAtomicity :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.RMWAtomicity
      (fixedGraph p initial a0 a1 hpre profile).po := by
  intro a _ _ _ _ hrmw
  exact False.elim (fixed_no_rmw a hrmw)

private theorem fixed_scPerLocation :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.SCPerLocation
      (fixedGraph p initial a0 a1 hpre profile).po := by
  let g := fixedGraph p initial a0 a1 hpre profile
  have hstep : ∀ x y, (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po) g.toByteGraph.communication)) x y →
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x <
        fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y := by
    intro x y h
    rcases h with hpo | ⟨_, b, hcom⟩
    · exact fixed_po_lt hpo
    · rcases hcom with hrf | hco | ⟨_, s, hrf, hco⟩
      · exact fixed_rf_lt hrf
      · exact fixed_co_lt hco
      · cases s with
        | initial =>
          have ⟨vw, hww⟩ : ∃ v, g.toByteGraph.writes y b v := by
            obtain ⟨_, _, _, hs2, _⟩ := hco
            exact ⟨_, fixed_base_sourceValue_iff.mp hs2⟩
          exact hrf.2.2 y vw hww
        | event w' =>
          have h1 := fixed_co_lt hco
          have h2 := fixed_rf_lt hrf
          obtain ⟨_, v2, _, hs2, _⟩ := hco
          have hwy : g.toByteGraph.writes y b v2 := fixed_base_sourceValue_iff.mp hs2
          have hle := hrf.2.2.2 y v2 hwy
          by_contra hge
          have : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y <
              fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x := by
            by_cases heq : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) y =
                fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) x
            · exfalso
              obtain ⟨vr, hry⟩ := hrf.1
              exact fixed_read_write_rank_ne (fixed_reads_cases hry) (fixed_writes_cases hwy) heq
            · omega
          have := hle this
          omega
  intro slice _ x hcycle
  have htc : ∀ a b,
      Rel.TC (Rel.restrict (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po) g.toByteGraph.communication)) slice) a b →
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) a <
        fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) b := by
    intro a b h
    induction h with
    | edge he => exact hstep _ _ he.2.1
    | tail _ he ih => exact Nat.lt_trans ih (hstep _ _ he.2.1)
  have hlt := htc x x hcycle
  omega

private theorem fixed_readBeforeWrite :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.CausalityReadBeforeWrite
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  intro r w b _ _ hcause hrf
  have h1 := fixed_cause_lt hcause
  have h2 := fixed_rf_lt hrf
  omega

private theorem fixed_writeBeforeRead :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.CausalityWriteBeforeRead
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  intro w r b s v hw _ hcause hco hrf
  have h1 := fixed_cause_lt hcause
  cases s with
  | initial =>
    have hcontra := hrf.2.2 w v hw
    omega
  | event w' =>
    have h2 := fixed_co_lt hco
    have hle := hrf.2.2.2 w v hw h1
    omega

private theorem fixed_memory_axioms :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.MemoryAxioms
      (fixedGraph p initial a0 a1 hpre profile).po
      ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile)) := by
  intro _
  exact ⟨fixed_rf_total, fixed_valueAgreement, fixed_coherenceStructure, fixed_coherenceComparability,
    fixed_coherenceRaces, fixed_coherenceAxiom, fixed_singleCopy, fixed_rmwAtomicity,
    fixed_scPerLocation, fixed_readBeforeWrite, fixed_writeBeforeRead⟩

end WitnessMemoryAxioms

-- ============================================================================
-- 7. CandidateConstraints & fixed_joint_nonvacuity
-- ============================================================================

theorem fixed_candidate_constraints (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    CandidateConstraints (fixedObserved p initial a0 a1 hpre profile)
      (fixedWitness p initial a0 a1 hpre profile) := by
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _ fixed_no_placementRead
      faultFree := ExecutionCandidate.complete_faultFree _ (fixed_complete p initial a0 a1 hpre profile)
      ownership := fixed_ownership
      programPoints := fixed_programPoints p initial a0 a1 hpre profile
      asyncIdentities := fixed_asyncIdentities
      asyncSlots := fixed_uniqueAsyncOrigins
      readsFromEndpoints := fixed_rfEndpoints
      coherenceEndpoints := fixed_coEndpoints
      scStructure := fixed_scStructure
      proxyFenceForms := ?_
      fullBarrierArrivals := ?_
      fullBarrierReturns := ?_
      barriers := fixed_barrier_protocol p initial a0 a1 hpre profile
      mbarriers := fixed_mbarrierProtocol
      mbarrierSerialization := by
        unfold ExecutionGraph.mbarrierCausalityCompatible
        intros
        simp_all [ExecutionGraph.mbarrierPosition, fixedWitness]
      bulkCompletion := fixed_bulkCompletion
      copyMBarrierCompletion := fixed_copyMBarrierCompletion
      shuffles := fixed_shuffle_protocol p initial a0 a1 hpre profile
      mma := fixed_mmaProtocol
      ldMatrix := fixed_ldMatrixProtocol
      wgmma := fixed_wgmmaProtocol
      memory := fixed_memory_axioms }
  · intro id point fence h
    change (fixedGraph p initial a0 a1 hpre profile).proxyFence? id = some (point, fence) at h
    rw [fixed_no_proxyFence] at h
    cases h
  · intro id point use ha
    rcases fixed_barrierArrival_cases id point use ha with ⟨_, _, _, rfl, _, _⟩
    exact ⟨by decide, by decide⟩
  · intro id point use hr
    rcases fixed_barrierReturn_cases id point use hr with ⟨_, _, _, rfl, _, _⟩
    exact ⟨by decide, by decide⟩

theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      Consistent e ∧ e.execution.Complete :=
  ⟨fixedObserved p initial a0 a1 hpre profile,
    ⟨fixed_admitted p profile initial,
      ⟨fixedWitness p initial a0 a1 hpre profile,
        fixed_candidate_constraints p initial a0 a1 hpre profile⟩⟩,
    fixed_complete p initial a0 a1 hpre profile⟩

#print axioms fixed_joint_nonvacuity

end Cutlass.Bug0007CtaReduce
