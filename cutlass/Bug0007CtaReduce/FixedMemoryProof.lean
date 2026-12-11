import Common.Proof.Execution.State.Observer
import Common.Proof.Relations.ReadWriteRaceRules
import cutlass.Bug0007CtaReduce.FixedBarrierProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

-- ============================================================================
-- 1. Physical Address Resolution & Causality Lifting
-- ============================================================================

private theorem f_access_atPhysical_iff {Byte : Type} (layout : Layout)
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
  · rintro ⟨i, hlay, rfl⟩
    exact ⟨acc.footprint.byteAt i, MemoryAccess.atAddress_byteAt acc i, hlay⟩

private theorem f_global_atPhysical_iff (p : Params)
    (hbound : ∀ buffer, p.base buffer + 256 ≤ 2^64)
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    (buf : Buffer) (t : Tid) (x : ℝ) (byte : PhysicalByte) (v : SymbolicByte) :
    (fixedGlobalAccess p buf t (hbound buf) x).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨buf.alloc, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 x i := by
  rw [f_access_atPhysical_iff]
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
      have h1 : (p.base buf + 4 * t.val + i.val) % 2^64 = p.base buf + 4 * t.val + i.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (p.base buf + (4 * t.val + i.val)) % 2^64 = p.base buf + (4 * t.val + i.val) := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    have hmem : (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val))⟩ =
        some ⟨buf.alloc, 4 * t.val + i.val⟩ :=
      memory_global_buffer p hbound hdisj buf (4 * t.val + i.val) (by omega)
    simp only [fixedGlobalAccess, Footprint.byteAt] at hlay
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
      have h1 : (p.base buf + 4 * t.val + i.val) % 2^64 = p.base buf + 4 * t.val + i.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (p.base buf + (4 * t.val + i.val)) % 2^64 = p.base buf + (4 * t.val + i.val) := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; omega
    simp only [fixedGlobalAccess, Footprint.byteAt]
    rw [hadd]
    exact memory_global_buffer p hbound hdisj buf (4 * t.val + i.val) (by omega)

private theorem f_shared_atPhysical_iff (p : Params) (off : Nat) (hoff : off < 8)
    (hoff4 : off + 4 ≤ 8) (x : ℝ) (byte : PhysicalByte) (v : SymbolicByte) :
    (fixedSharedAccess off hoff x).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨5, off + i.val⟩ ∧ v = realBytes .f32 x i := by
  rw [f_access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    refine ⟨i, ?_, hv.symm⟩
    have hi : i.val < 4 := i.isLt
    have hlt : off + i.val < 8 := by omega
    have hm1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
    have hm2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
    simp only [fixedSharedAccess, Footprint.byteAt, memory, BitVec.toNat_ofNat] at hlay
    rw [hm1, hm2] at hlay
    split_ifs at hlay
    exact (Option.some.inj hlay).symm
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, rfl⟩
    have hi : i.val < 4 := i.isLt
    have hlt : off + i.val < 8 := by omega
    have hm1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
    have hm2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
    simp only [fixedSharedAccess, Footprint.byteAt, memory, BitVec.toNat_ofNat]
    rw [hm1, hm2]
    simp [hlt]

private theorem f_global_layoutAt (p : Params)
    (hbound : ∀ buffer, p.base buffer + 256 ≤ 2^64)
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {e : ExecutionGraph SymbolicByte} (hevLay : e.eventLayouts = none) (hlay_eq : e.layout = (memory p).layout)
    (id : Nat) (buf : Buffer) (t : Tid) (x : ℝ) (i : Fin 4) :
    e.layoutAt id ((fixedGlobalAccess p buf t (hbound buf) x).footprint.byteAt i) =
      some ⟨buf.alloc, 4 * t.val + i.val⟩ := by
  have ht := t.isLt; have hi : i.val < 4 := i.isLt; have hb := hbound buf
  have hmod : (p.base buf + 4 * t.val) % 2^64 = p.base buf + 4 * t.val := Nat.mod_eq_of_lt (by omega)
  have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * t.val)).toNat + i.val) =
      BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, hmod]
    have h1 : (p.base buf + 4 * t.val + i.val) % 2^64 = p.base buf + 4 * t.val + i.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (p.base buf + (4 * t.val + i.val)) % 2^64 = p.base buf + (4 * t.val + i.val) := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  simp only [ExecutionGraph.layoutAt, hevLay, hlay_eq, fixedGlobalAccess, Footprint.byteAt]
  rw [hadd]
  exact memory_global_buffer p hbound hdisj buf (4 * t.val + i.val) (by omega)

private theorem f_shared_layoutAt {e : ExecutionGraph SymbolicByte} (p : Params)
    (hevLay : e.eventLayouts = none) (hlay_eq : e.layout = (memory p).layout)
    (id : Nat) (off : Nat) (hoff : off < 8) (hoff4 : off + 4 ≤ 8) (x : ℝ) (i : Fin 4) :
    e.layoutAt id ((fixedSharedAccess off hoff x).footprint.byteAt i) = some ⟨5, off + i.val⟩ := by
  have hi : i.val < 4 := i.isLt
  have hlt : off + i.val < 8 := by omega
  have hm1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
  have hm2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
  simp only [ExecutionGraph.layoutAt, hevLay, hlay_eq, fixedSharedAccess, Footprint.byteAt, memory, BitVec.toNat_ofNat]
  rw [hm1, hm2]
  simp [hlt]

private theorem f_mk_accessesAddress {g : ExecutionGraph SymbolicByte}
    (id : Nat) (ev : Event SymbolicByte) (m : MemoryOperation SymbolicByte)
    (he : g.event? id = some ev) (hm : ev.memory? = some m)
    (acc : MemoryAccess SymbolicByte) (hacc : m.read = some acc ∨ m.write = some acc)
    (i : Fin acc.footprint.size) (byte : PhysicalByte)
    (hlay : g.layoutAt id (acc.footprint.byteAt i) = some byte) :
    g.accessesAddress id (acc.footprint.byteAt i) byte :=
  ⟨hlay, m, acc, by simp [ExecutionGraph.memory?, he, hm], hacc, acc.footprint.at_mem i⟩

private theorem fixed_ordinaryCause_into_wgmma {g : ExecutionGraph SymbolicByte}
    {barriers : BarrierMatching} {mbarriers : MBarrierMatching}
    {b : PhysicalByte} {x y : Nat}
    (h : g.ordinaryCause barriers b x y) :
    g.wgmmaAwareCause barriers mbarriers b x y :=
  g.copy_aware_cause_subset_wgmma_cause barriers mbarriers b
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers b h)

-- ============================================================================
-- 2. Write Classification and Physical Disjointness
-- ============================================================================

private theorem fixed_writes_cases {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (wid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes wid byte v) :
    (∃ (t : Tid) (i : Fin 4), isWarpLeaderF t = true ∧
      byte = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧
      v = realBytes .f32 (d t).warpSum0 i ∧
      (w.graph (.single e)).event? wid = some (fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t).warpSum0))) ∨
    (∃ (t : Tid) (i : Fin 4),
      let d0 := if isWarpLeaderF t then 0 else 5
      byte = ⟨2, 4 * t.val + i.val⟩ ∧
      v = realBytes .f32 (d t).sh0_out i ∧
      (w.graph (.single e)).event? wid = some (fMemStoreEvent t (62 - d0) (fixedGlobalAccess p .out0 t (noWrap .out0) (d t).sh0_out))) ∨
    (∃ (t : Tid) (i : Fin 4), isWarpLeaderF t = true ∧
      byte = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧
      v = realBytes .f32 (d t).warpSum1 i ∧
      (w.graph (.single e)).event? wid = some (fMemStoreEvent t 91 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t).warpSum1))) ∨
    (∃ (t : Tid) (i : Fin 4),
      let d1 := if isWarpLeaderF t then 0 else 10
      byte = ⟨3, 4 * t.val + i.val⟩ ∧
      v = realBytes .f32 (d t).sh1_out i ∧
      (w.graph (.single e)).event? wid = some (fMemStoreEvent t (107 - d1) (fixedGlobalAccess p .out1 t (noWrap .out1) (d t).sh1_out))) := by
  let g := w.graph (.single e)
  obtain ⟨op, hop, acc, hacc, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases he : g.event? wid with
  | none => simp [g, he] at hop
  | some ev =>
    simp only [g, he, Option.bind_some] at hop
    have hmem := (fixed_graph_events_mem d hd ev).mp (List.mem_of_getElem? he)
    rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
    · subst hstart; simp [Event.memory?] at hop
    · simp only [FixedThreadData.threadEvents, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst0 |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst1 |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst0 <;> cases hst0)) <;>
      (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst1 <;> cases hst1)) <;>
      first
      | (simp only [Event.memory?, fStartEvent, fShflBflyEvent, fShflIdxEvent,
          fBarArriveEvent, fBarReturnEvent, fExitEvent] at hop; cases hop; done)
      | (simp only [Event.memory?, fMemLoadEvent] at hop; cases hop; dsimp only at hacc; cases hacc; done)
      | (simp only [Event.memory?, fMemStoreEvent] at hop; cases hop; dsimp only at hacc; cases hacc; exact Or.inl (by
           rw [show g.toByteGraph.layoutAt wid = (memory p).layout from rfl] at hat
           change (fixedSharedAccess (if t.val < 32 then 0 else 4) _ (d t).warpSum0).atPhysical (memory p).layout byte v at hat
           rw [f_shared_atPhysical_iff p _ (by split_ifs <;> omega) (by split_ifs <;> omega)] at hat
           rcases hat with ⟨i, rfl, rfl⟩
           exact ⟨t, i, hl, rfl, rfl, rfl⟩))
      | (simp only [Event.memory?, fMemStoreEvent] at hop; cases hop; dsimp only at hacc; cases hacc; exact Or.inr (Or.inl (by
           rw [show g.toByteGraph.layoutAt wid = (memory p).layout from rfl] at hat
           change (fixedGlobalAccess p .out0 t (noWrap .out0) (d t).sh0_out).atPhysical (memory p).layout byte v at hat
           rw [f_global_atPhysical_iff p noWrap hdisj .out0] at hat
           rcases hat with ⟨i, rfl, rfl⟩
           exact ⟨t, i, rfl, rfl, rfl⟩)))
      | (simp only [Event.memory?, fMemStoreEvent] at hop; cases hop; dsimp only at hacc; cases hacc; exact Or.inr (Or.inr (Or.inl (by
           rw [show g.toByteGraph.layoutAt wid = (memory p).layout from rfl] at hat
           change (fixedSharedAccess (if t.val < 32 then 0 else 4) _ (d t).warpSum1).atPhysical (memory p).layout byte v at hat
           rw [f_shared_atPhysical_iff p _ (by split_ifs <;> omega) (by split_ifs <;> omega)] at hat
           rcases hat with ⟨i, rfl, rfl⟩
           exact ⟨t, i, hl, rfl, rfl, rfl⟩))))
      | (simp only [Event.memory?, fMemStoreEvent] at hop; cases hop; dsimp only at hacc; cases hacc; exact Or.inr (Or.inr (Or.inr (by
           rw [show g.toByteGraph.layoutAt wid = (memory p).layout from rfl] at hat
           change (fixedGlobalAccess p .out1 t (noWrap .out1) (d t).sh1_out).atPhysical (memory p).layout byte v at hat
           rw [f_global_atPhysical_iff p noWrap hdisj .out1] at hat
           rcases hat with ⟨i, rfl, rfl⟩
           exact ⟨t, i, rfl, rfl, rfl⟩))))
    · subst hend; simp [Event.memory?] at hop
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      rcases hobs with ⟨site, _, rfl⟩
      simp only [observerEvent, Event.memory?] at hop
      cases hop; cases hacc

-- ============================================================================
-- 3. No Data Races & Untaintedness Helpers
-- ============================================================================

private theorem no_write_on_in0_or_in1 {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (b : PhysicalByte) (hb : b.allocation = 0 ∨ b.allocation = 1) :
    ∀ wid v, ¬ (w.graph (.single e)).toByteGraph.writes wid b v := by
  intro wid v hw
  rcases fixed_writes_cases hdisj d hd wid b v hw with
    ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
  rcases hb with h | h <;> simp at h

private theorem f_read_access_bytes_subset {p : Params} {initial : InitialMemory}
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (rid : Nat) (acc : MemoryAccess SymbolicByte)
    (he : (w.graph (.single e)).event? rid = some (fMemLoadEvent t inst acc))
    (b : PhysicalByte) (vb : SymbolicByte)
    (hr : (w.graph (.single e)).toByteGraph.reads rid b vb) :
    acc.atPhysical (memory p).layout b vb := by
  obtain ⟨op, hop, acc', hacc, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, Option.bind_some,
    fMemLoadEvent, Event.memory?] at hop
  cases hop; cases hacc
  exact hat

private theorem fixed_shared_writes_no_race {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (b : PhysicalByte) (hb5 : b.allocation = 5)
    (w1 w2 : Nat) (v1 v2 : SymbolicByte)
    (hw1 : (w.graph (.single e)).toByteGraph.writes w1 b v1)
    (hw2 : (w.graph (.single e)).toByteGraph.writes w2 b v2) :
    ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) w1 w2 := by
  let g := w.graph (.single e)
  rintro ⟨b', ⟨hne, _, hconf⟩, hnot1, hnot2, _⟩
  have hsame : ∃ t1 : Tid, isWarpLeaderF t1 = true ∧
      ((g.event? w1 = some (fMemStoreEvent t1 45 (fixedSharedAccess (if t1.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t1).warpSum0)) ∧
        g.event? w2 = some (fMemStoreEvent t1 91 (fixedSharedAccess (if t1.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t1).warpSum1))) ∨
       (g.event? w1 = some (fMemStoreEvent t1 91 (fixedSharedAccess (if t1.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t1).warpSum1)) ∧
        g.event? w2 = some (fMemStoreEvent t1 45 (fixedSharedAccess (if t1.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t1).warpSum0)))) := by
    have hbw : ∀ x bx vx, g.toByteGraph.writes x bx vx → bx.allocation = 5 →
        ∃ t : Tid, isWarpLeaderF t = true ∧ ∃ i : Fin 4, bx = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧
          ((g.event? x = some (fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t).warpSum0))) ∨
           (g.event? x = some (fMemStoreEvent t 91 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (d t).warpSum1)))) := by
      intro x bx vx hwx hbx
      rcases fixed_writes_cases hdisj d hd x bx vx hwx with
        ⟨t, i, hl, hb, _, hex⟩ | ⟨_, _, hb, _⟩ | ⟨t, i, hl, hb, _, hex⟩ | ⟨_, _, hb, _⟩
      · exact ⟨t, hl, i, hb, Or.inl hex⟩
      · rw [hb] at hbx; cases hbx
      · exact ⟨t, hl, i, hb, Or.inr hex⟩
      · rw [hb] at hbx; cases hbx
    obtain ⟨t1, hl1, i1, hb1, hex1⟩ := hbw w1 b v1 hw1 hb5
    obtain ⟨t2, hl2, i2, hb2, hex2⟩ := hbw w2 b v2 hw2 hb5
    have hlt12 : t1.val < 32 ↔ t2.val < 32 := by
      have hh : (if t1.val < 32 then 0 else 4) + i1.val = (if t2.val < 32 then 0 else 4) + i2.val := by
        have := congrArg PhysicalByte.offset (hb1.symm.trans hb2); simpa using this
      have := i1.isLt; have := i2.isLt
      split_ifs at hh <;> omega
    have hteq : t1 = t2 := by
      have hm1 : t1.val % 32 = 0 := by simpa [isWarpLeaderF] using hl1
      have hm2 : t2.val % 32 = 0 := by simpa [isWarpLeaderF] using hl2
      have hlt1 := t1.isLt; have hlt2 := t2.isLt
      apply Fin.ext; omega
    subst t2
    rcases hex1 with h1a | h1b <;> rcases hex2 with h2a | h2b
    · exact False.elim (hne (hc.programPoints w1 w2 ⟨thread t1, 45, 0, 0⟩
        (by simp [g, ExecutionGraph.programPoint, h1a, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
        (by simp [g, ExecutionGraph.programPoint, h2a, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])))
    · exact ⟨t1, hl1, Or.inl ⟨h1a, h2b⟩⟩
    · exact ⟨t1, hl1, Or.inr ⟨h1b, h2a⟩⟩
    · exact False.elim (hne (hc.programPoints w1 w2 ⟨thread t1, 91, 0, 0⟩
        (by simp [g, ExecutionGraph.programPoint, h1b, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
        (by simp [g, ExecutionGraph.programPoint, h2b, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  obtain ⟨t1, _, hord⟩ := hsame
  rcases hconf with ⟨⟨vx, hwx⟩, ⟨vy, hry⟩ | ⟨vy, hwy⟩⟩ | ⟨⟨vx, hrx⟩, _⟩
  · obtain ⟨op, hop, acc, hacc, _⟩ := hry
    rcases hord with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      (simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, h2, Option.bind_some, fMemStoreEvent, Event.memory?] at hop
       cases hop; cases hacc)
  · have mkSameAddrCause : ∀ x y (ix iy : Nat) (wx wy : ℝ),
        g.event? x = some (fMemStoreEvent t1 ix (fixedSharedAccess (if t1.val < 32 then 0 else 4) (by split_ifs <;> omega) wx)) →
        g.event? y = some (fMemStoreEvent t1 iy (fixedSharedAccess (if t1.val < 32 then 0 else 4) (by split_ifs <;> omega) wy)) →
        ix < iy →
        (∃ v, g.toByteGraph.writes x b' v) →
        (∃ v, g.toByteGraph.writes y b' v) →
        w.cause (.single e) b' x y := by
      intro x y ix iy wx wy hx hy hix ⟨vx', hwx'⟩ ⟨vy', hwy'⟩
      obtain ⟨op1, hop1, acc1, hacc1, hat1⟩ := hwx'
      obtain ⟨op2, hop2, acc2, hacc2, hat2⟩ := hwy'
      simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hx, hy, Option.bind_some, fMemStoreEvent, Event.memory?] at hop1 hop2
      cases hop1; cases hacc1; cases hop2; cases hacc2
      let off := if t1.val < 32 then 0 else 4
      have hoff : off < 8 := by dsimp [off]; split_ifs <;> decide
      have hoff4 : off + 4 ≤ 8 := by dsimp [off]; split_ifs <;> decide
      change (fixedSharedAccess off hoff wx).atPhysical (memory p).layout b' vx' at hat1
      change (fixedSharedAccess off hoff wy).atPhysical (memory p).layout b' vy' at hat2
      rw [f_shared_atPhysical_iff p off hoff hoff4] at hat1 hat2
      rcases hat1 with ⟨i1, hb1', _⟩; rcases hat2 with ⟨i2, hb2', _⟩
      have hieq : i1 = i2 := Fin.ext (by have := congrArg PhysicalByte.offset (hb1'.symm.trans hb2'); dsimp only at this; have := i1.isLt; have := i2.isLt; omega)
      subst i2
      have hpo : g.po x y := ⟨⟨thread t1, ix, 0, 0⟩, ⟨thread t1, iy, 0, 0⟩,
        by simp [g, ExecutionGraph.programPoint, hx, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint],
        by simp [g, ExecutionGraph.programPoint, hy, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint],
        ⟨rfl, Or.inl hix⟩⟩
      have hax1 : g.accessesAddress x ((fixedSharedAccess off hoff wx).footprint.byteAt i1) b' := by
        rw [hb1']
        exact f_mk_accessesAddress x _ _ hx (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) i1 _
          (f_shared_layoutAt p rfl rfl x off hoff hoff4 wx i1)
      have hax2 : g.accessesAddress y ((fixedSharedAccess off hoff wy).footprint.byteAt i1) b' := by
        rw [hb1']
        exact f_mk_accessesAddress y _ _ hy (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) i1 _
          (f_shared_layoutAt p rfl rfl y off hoff hoff4 wy i1)
      have heqaddr : (fixedSharedAccess off hoff wx).footprint.byteAt i1 =
          (fixedSharedAccess off hoff wy).footprint.byteAt i1 := by
        simp [fixedSharedAccess, Footprint.byteAt]
      rw [← heqaddr] at hax2
      have hcta : g.sameCTA x y := ⟨_, _, thread t1, thread t1, hx, hy,
        by simp [fMemStoreEvent, EventOrigin.participant], by simp [fMemStoreEvent, EventOrigin.participant], rfl⟩
      have hpx : g.memoryProxy x .generic := ⟨_, by simp [g, ExecutionGraph.memory?, hx, fMemStoreEvent, Event.memory?]; rfl, rfl⟩
      have hpy : g.memoryProxy y .generic := ⟨_, by simp [g, ExecutionGraph.memory?, hy, fMemStoreEvent, Event.memory?]; rfl, rfl⟩
      have hoc : g.ordinaryCause w.barriers b' x y :=
        Or.inl (Or.inl (Or.inl ⟨_, _, .generic, .generic, hax1, hax2, hpx, hpy,
          Or.inr (Or.inl ⟨rfl, rfl, hcta, Rel.TC.edge (Or.inl hpo)⟩)⟩))
      exact fixed_ordinaryCause_into_wgmma hoc
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot1 (mkSameAddrCause w1 w2 45 91 (d t1).warpSum0 (d t1).warpSum1 h1 h2 (by decide) ⟨vx, hwx⟩ ⟨vy, hwy⟩)
    · exact hnot2 (mkSameAddrCause w2 w1 45 91 (d t1).warpSum0 (d t1).warpSum1 h2 h1 (by decide) ⟨vy, hwy⟩ ⟨vx, hwx⟩)
  · obtain ⟨op, hop, acc, hacc, _⟩ := hrx
    rcases hord with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      (simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, h1, Option.bind_some, fMemStoreEvent, Event.memory?] at hop
       cases hop; cases hacc)

private theorem f_param_atPhysical_iff (p : Params) (slot : Fin 4)
    (byte : PhysicalByte) (v : SymbolicByte) :
    (fixedParamAccess p slot).atPhysical (memory p).layout byte v →
      ∃ i : Fin 8, byte = ⟨4, 8 * slot.val + i.val⟩ ∧
        v = integerBytes 8 (parameterPointer p slot.val) i := by
  intro h
  rw [f_access_atPhysical_iff] at h
  rcases h with ⟨i, hlay, hv⟩
  refine ⟨i, ?_, hv.symm⟩
  have hres := parameter_byte_resolves p slot (parameterPointer p slot.val) i
  simp only [fixedParamAccess] at hlay
  rw [hres] at hlay
  exact (Option.some.inj hlay).symm

private theorem f_observer_access_physical_unique {p : Params}
    (site : GlobalObservationSite) (hres : (memory p).layout site.address = some site.physical)
    (val : SymbolicByte) (byte : PhysicalByte) (rval : SymbolicByte)
    (h : (⟨singletonFootprint site.address, fun _ => val⟩ : MemoryAccess SymbolicByte).atPhysical (memory p).layout byte rval) :
    byte = site.physical ∧ rval = val := by
  rw [f_access_atPhysical_iff] at h
  rcases h with ⟨i, hlay, rfl⟩
  have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  have haddr : ({ space := site.address.space, offset := BitVec.ofNat 64 (site.address.offset.toNat + i.val) } : ByteAddress) =
      site.address := by
    rcases site.address with ⟨sp, off⟩
    simp [hi0]
  simp only [singletonFootprint, Footprint.byteAt] at hlay
  rw [haddr, hres] at hlay
  exact ⟨(Option.some.inj hlay).symm, rfl⟩

private theorem fixed_end_event_exists {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64} {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    ∃ finish, (w.graph (.single e)).event? finish =
      some ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ :=
  List.mem_iff_getElem?.mp ((fixed_graph_events_mem d hd _).mpr (Or.inr (Or.inr (Or.inl rfl))))

private theorem fixed_write_cause_to_observer {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (rid wid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (her : (w.graph (.single e)).event? rid =
      some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes wid site.physical written) :
    w.cause (.single e) site.physical wid rid := by
  let g := w.graph (.single e)
  have hglobal : ∃ d, site.address.space = .global d := e.domain.global site hs
  have hresolved : (memory p).layout site.address = some site.physical := e.domain.resolved site hs
  have halloc_ne5 : site.physical.allocation ≠ 5 := by
    rcases hglobal with ⟨dev, hdev⟩
    cases dev with
    | zero =>
      simp only [memory, hdev] at hresolved
      split_ifs at hresolved
      all_goals first | cases hresolved | (have h := Option.some.inj hresolved; rw [← h]; simp)
    | succ d' =>
      simp [memory, hdev] at hresolved
  obtain ⟨finish, hfinish⟩ := fixed_end_event_exists d hd
  have hr : g.memory? rid = some
      ⟨.observer geometry.launch, .load, ⟨.relaxed, some .sys, .generic⟩,
        some ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩, none⟩ := by
    simp [g, ExecutionGraph.memory?, her, observerEvent, Event.memory?]
  have hraddress : g.accessesAddress rid site.address site.physical :=
    ⟨hresolved, _, ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩,
      hr, Or.inl rfl, by simp [singletonFootprint, Footprint.contains]⟩
  have hobs : g.completionSW finish rid :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, hfinish, her, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  rcases fixed_writes_cases hdisj d hd wid site.physical written hw with
    ⟨t, _, _, hphy, _, _⟩ | ⟨t, i, hphy, _, hew⟩ | ⟨t, _, _, hphy, _, _⟩ | ⟨t, i, hphy, _, hew⟩
  · rw [hphy] at halloc_ne5; exact False.elim (halloc_ne5 rfl)
  · obtain ⟨exitId, hexit⟩ := fixed_event_of_thread_mem d hd t
      (fExitEvent t (108 - if isWarpLeaderF t then 0 else 10))
      (by simp [FixedThreadData.threadEvents])
    have hpo : g.po wid exitId := fixed_po_of_inst_lt hew hexit rfl rfl rfl (by
      dsimp only; split_ifs <;> omega)
    have hdone : g.completionSW exitId finish :=
      Or.inl ⟨_, _, ⟨thread t, 108 - if isWarpLeaderF t then 0 else 10, 0, 0⟩, geometry.launch,
        hexit, hfinish, rfl, rfl, rfl, rfl, geometry.threadId_launch (coord t)⟩
    have hlay : g.layoutAt wid ((fixedGlobalAccess p .out0 t (noWrap .out0) (d t).sh0_out).footprint.byteAt i) =
        some site.physical := by
      rw [hphy]; exact f_global_layoutAt p noWrap hdisj rfl rfl wid .out0 t (d t).sh0_out i
    have hwaddress : g.accessesAddress wid
        ((fixedGlobalAccess p .out0 t (noWrap .out0) (d t).sh0_out).footprint.byteAt i) site.physical :=
      f_mk_accessesAddress wid _ _ hew (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) i _ hlay
    have hpw : g.memoryProxy wid .generic :=
      ⟨_, by simp [g, ExecutionGraph.memory?, hew, fMemStoreEvent, Event.memory?]; rfl, rfl⟩
    exact fixed_ordinaryCause_into_wgmma
      (g.completion_cause_from_exit w.barriers site.physical wid exitId finish rid _ site.address
        .generic .generic hwaddress hraddress hpw ⟨_, hr, rfl⟩ (by decide) hpo hdone hobs)
  · rw [hphy] at halloc_ne5; exact False.elim (halloc_ne5 rfl)
  · obtain ⟨exitId, hexit⟩ := fixed_event_of_thread_mem d hd t
      (fExitEvent t (108 - if isWarpLeaderF t then 0 else 10))
      (by simp [FixedThreadData.threadEvents])
    have hpo : g.po wid exitId := fixed_po_of_inst_lt hew hexit rfl rfl rfl (by
      dsimp only; split_ifs <;> omega)
    have hdone : g.completionSW exitId finish :=
      Or.inl ⟨_, _, ⟨thread t, 108 - if isWarpLeaderF t then 0 else 10, 0, 0⟩, geometry.launch,
        hexit, hfinish, rfl, rfl, rfl, rfl, geometry.threadId_launch (coord t)⟩
    have hlay : g.layoutAt wid ((fixedGlobalAccess p .out1 t (noWrap .out1) (d t).sh1_out).footprint.byteAt i) =
        some site.physical := by
      rw [hphy]; exact f_global_layoutAt p noWrap hdisj rfl rfl wid .out1 t (d t).sh1_out i
    have hwaddress : g.accessesAddress wid
        ((fixedGlobalAccess p .out1 t (noWrap .out1) (d t).sh1_out).footprint.byteAt i) site.physical :=
      f_mk_accessesAddress wid _ _ hew (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) i _ hlay
    have hpw : g.memoryProxy wid .generic :=
      ⟨_, by simp [g, ExecutionGraph.memory?, hew, fMemStoreEvent, Event.memory?]; rfl, rfl⟩
    exact fixed_ordinaryCause_into_wgmma
      (g.completion_cause_from_exit w.barriers site.physical wid exitId finish rid _ site.address
        .generic .generic hwaddress hraddress hpw ⟨_, hr, rfl⟩ (by decide) hpo hdone hobs)

private theorem fixed_observer_operation_no_race {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (rid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (her : (w.graph (.single e)).event? rid =
      some (observerEvent geometry.launch site (e.observed site.physical))) :
    ∀ other, ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) rid other ∧
      ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) other rid := by
  let g := w.graph (.single e)
  have hm : g.memory? rid = some
      ⟨.observer geometry.launch, .load, ⟨.relaxed, some .sys, .generic⟩,
        some ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩, none⟩ := by
    simp [g, ExecutionGraph.memory?, her, observerEvent, Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨op, hop, acc, hwrite, _⟩ := hw
    have heq := Option.some.inj (hop.symm.trans hm)
    subst op; cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨op, hop, acc, hread, hphys⟩ := hr
    have heq := Option.some.inj (hop.symm.trans hm)
    subst op; cases hread
    have hb := f_observer_access_physical_unique site (e.domain.resolved site hs)
      (e.observed site.physical) byte readValue hphys
    rw [hb.1] at hw ⊢
    exact fixed_write_cause_to_observer hdisj d hd rid write site hs her written hw

private theorem f_shared_access_shape (off : Nat) (hoff : off < 8)
    (hoff4 : off = 0 ∨ off = 4) (x : ℝ) :
    (fixedSharedAccess off hoff x).footprint.size = 4 ∧
    (fixedSharedAccess off hoff x).footprint.base.toNat % 4 = 0 := by
  refine ⟨rfl, ?_⟩
  simp only [fixedSharedAccess, BitVec.toNat_ofNat]
  rcases hoff4 with rfl | rfl <;> decide

private theorem f_global_access_shape (p : Params) (b : Buffer) (t : Tid)
    (hno : p.base b + 256 ≤ 2^64) (ha : p.base b % 4 = 0) (x : ℝ) :
    (fixedGlobalAccess p b t hno x).footprint.size = 4 ∧
    (fixedGlobalAccess p b t hno x).footprint.base.toNat % 4 = 0 := by
  refine ⟨rfl, ?_⟩
  simp only [fixedGlobalAccess, BitVec.toNat_ofNat]
  have ht := t.isLt
  have hlt : p.base b + 4 * t.val < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

private theorem fixed_operation_memory_regime {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (haligned : ∀ buffer, p.base buffer % 4 = 0)
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (w.graph (.single e)).memory? id = some op) :
    (∀ other, ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) id other ∧
      ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) other id) ∨
    (op.wellFormed ∧ ∀ access, (op.read = some access ∨ op.write = some access) →
      access.footprint.size = 4 ∧ access.footprint.base.toNat % 4 = 0) := by
  let g := w.graph (.single e)
  simp only [ExecutionGraph.memory?] at hm
  cases he : g.event? id with
  | none => simp [g, he] at hm
  | some ev =>
    simp only [g, he, Option.bind_some] at hm
    have hmem := (fixed_graph_events_mem d hd ev).mp (List.mem_of_getElem? he)
    rcases hmem with hstart | ⟨t, ht⟩ | hend | hobs
    · subst hstart; simp [Event.memory?] at hm
    · simp only [FixedThreadData.threadEvents, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false, or_assoc] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst0 |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hst1 |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst0 <;> cases hst0)) <;>
      (try (cases hl : isWarpLeaderF t <;> simp [hl, fMemStoreEvent] at hst1 <;> cases hst1)) <;>
      first
      | (simp only [Event.memory?, fStartEvent, fShflBflyEvent, fShflIdxEvent,
          fBarArriveEvent, fBarReturnEvent, fExitEvent] at hm; cases hm; done)
      | (left
         simp only [fMemLoadEvent, Event.memory?] at hm
         cases hm
         apply ByteGraph.readonly_no_race_of_unwritten_reads
         · intro byte written hw
           obtain ⟨op', hop', acc', hwrite, _⟩ := hw
           simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, Option.bind_some,
             fMemLoadEvent, Event.memory?] at hop'
           cases hop'; dsimp only at hwrite; cases hwrite
         · intro byte readVal hr write written hw
           obtain ⟨op', hop', acc', hread, hphys⟩ := hr
           simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, Option.bind_some,
             fMemLoadEvent, Event.memory?] at hop'
           cases hop'; dsimp only at hread; cases hread
           rw [show g.toByteGraph.layoutAt id = (memory p).layout from rfl] at hphys
           obtain ⟨i, rfl, _⟩ := f_param_atPhysical_iff p _ byte readVal hphys
           rcases fixed_writes_cases hdisj d hd write _ written hw with
             ⟨_, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ <;> simp at hb
         done)
      | (right
         simp only [fMemLoadEvent, fMemStoreEvent, Event.memory?] at hm
         cases hm
         refine ⟨by simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed], fun acc hacc => ?_⟩
         dsimp only at hacc
         rcases hacc with hr | hw
         · cases hr
           all_goals first
             | exact f_shared_access_shape _ _ (Or.inr rfl) _
             | exact f_shared_access_shape _ _ (Or.inl rfl) _
             | exact f_global_access_shape p _ t (noWrap _) (haligned _) _
         · cases hw
           all_goals first
             | exact f_shared_access_shape _ _ (by split_ifs <;> simp) _
             | exact f_global_access_shape p _ t (noWrap _) (haligned _) _)
    · subst hend; simp [Event.memory?] at hm
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      rcases hobs with ⟨site, hs, rfl⟩
      exact Or.inl (fixed_observer_operation_no_race hdisj d hd id site hs he)

theorem fixed_noMixedSizeRace {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (haligned : ∀ buffer, p.base buffer % 4 = 0)
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace (w.graph (.single e)).po (w.cause (.single e)) := by
  let g := w.graph (.single e)
  intro x y hrace
  have hraceCopy := hrace
  obtain ⟨byte, hconflict, _, _, _⟩ := hraceCopy
  obtain ⟨mx, ny, a, b, hxm, hyn, _, _, hov⟩ := hconflict.2.1
  rcases fixed_operation_memory_regime haligned hdisj d hd x mx hxm with hx | ⟨hm, hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases fixed_operation_memory_regime haligned hdisj d hd y ny hyn with hy | ⟨hn, hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap g.toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1

-- ============================================================================
-- 4. Global Input Value Soundness (in0, in1)
-- ============================================================================

theorem fixed_read_inputs {p : Params} {initial : InitialMemory}
    {a0 a1 : Tid → ℝ} (hpre : Pre p initial a0 a1) {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p hpre.noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    ∀ t : Tid, (d t).in0Val = a0 t ∧ (d t).in1Val = a1 t := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.aligned hpre.disjoint d hd)
  intro t
  let d0 := if isWarpLeaderF t then 0 else 5
  have readBuf : ∀ (buf : Buffer) (hbuf : buf.alloc = 0 ∨ buf.alloc = 1) (inst : Nat) (x : ℝ)
      (rid : Nat) (he : g.event? rid = some (fMemLoadEvent t inst (fixedGlobalAccess p buf t (hpre.noWrap buf) x))),
      (∀ i : Fin 4, initial ⟨buf.alloc, 4 * t.val + i.val⟩ = realBytes .f32 (if buf = .in0 then a0 t else a1 t) i) →
      x = (if buf = .in0 then a0 t else a1 t) := by
    intro buf hbuf inst x rid he hinit
    have hbytes : ∀ i : Fin FloatFormat.f32.bytes,
        realBytes .f32 x i = realBytes .f32 (if buf = .in0 then a0 t else a1 t) i := by
      intro i
      let byte : PhysicalByte := ⟨buf.alloc, 4 * t.val + i.val⟩
      have hread : g.toByteGraph.reads rid byte (realBytes .f32 x i) := by
        refine ⟨⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
            some (fixedGlobalAccess p buf t (hpre.noWrap buf) x), none⟩,
          by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, fMemLoadEvent, Event.memory?],
          _, rfl, ?_⟩
        change (fixedGlobalAccess p buf t (hpre.noWrap buf) x).atPhysical (memory p).layout byte (realBytes .f32 x i)
        rw [f_global_atPhysical_iff p hpre.noWrap hpre.disjoint buf]
        exact ⟨i, rfl, rfl⟩
      have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
        rintro (⟨w', v', hw', _⟩ | ⟨w1, _, v1, _, hw1, _⟩)
        · exact no_write_on_in0_or_in1 hpre.disjoint d hd byte hbuf w' v' hw'
        · exact no_write_on_in0_or_in1 hpre.disjoint d hd byte hbuf w1 v1 hw1
      obtain ⟨s, _, hrf, _⟩ := laws.sources rid byte ⟨_, hread⟩ huntainted
      have hval := laws.values rid byte s _ hread huntainted hrf
      cases s with
      | initial =>
        simp only [ByteGraph.sourceValue, ExecutionGraph.toByteGraph, g, ConsistencyWitness.graph,
          ObservedExecution.toGraph, fixedKernel] at hval
        exact hval.symm.trans (hinit i)
      | event w' =>
        exact False.elim (no_write_on_in0_or_in1 hpre.disjoint d hd byte hbuf w' (realBytes .f32 x i) hval)
    exact represented_real_unique .f32 (realBytes .f32 x) x _ (realBytes_represents .f32 x) hbytes
  constructor
  · obtain ⟨r0, hr0⟩ := fixed_event_of_thread_mem d hd t
      (fMemLoadEvent t 10 (fixedGlobalAccess p .in0 t (hpre.noWrap .in0) (d t).in0Val))
      (by simp [FixedThreadData.threadEvents])
    have h := readBuf .in0 (Or.inl rfl) 10 (d t).in0Val r0 hr0 (hpre.input0 t)
    simpa using h
  · obtain ⟨r1, hr1⟩ := fixed_event_of_thread_mem d hd t
      (fMemLoadEvent t (65 - d0) (fixedGlobalAccess p .in1 t (hpre.noWrap .in1) (d t).in1Val))
      (by simp [d0, FixedThreadData.threadEvents])
    have h := readBuf .in1 (Or.inr rfl) (65 - d0) (d t).in1Val r1 hr1 (hpre.input1 t)
    simpa using h

-- ============================================================================
-- 5. Shared Memory Cross-Warp Visibility (Round 0 with PR #3600 Barrier, Round 1)
-- ============================================================================

private theorem f_generic_shared_barrier_cause {p : Params} {initial : InitialMemory}
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (a_id b_id arr_id ret_id : Nat) (ta tb : Tid) (ia ib : Nat) (k : Fin 4)
    (off : Nat) (hoff : off < 8) (hoff4 : off + 4 ≤ 8) (va vb : ℝ)
    (opa opb : MemoryOperation SymbolicByte)
    (hea : (w.graph (.single e)).event? a_id = some ⟨.program ⟨thread ta, ia, 0, 0⟩, .memory opa⟩)
    (heb : (w.graph (.single e)).event? b_id = some ⟨.program ⟨thread tb, ib, 0, 0⟩, .memory opb⟩)
    (hacca : opa.read = some (fixedSharedAccess off hoff va) ∨ opa.write = some (fixedSharedAccess off hoff va))
    (haccb : opb.read = some (fixedSharedAccess off hoff vb) ∨ opb.write = some (fixedSharedAccess off hoff vb))
    (hpa : opa.attributes.proxy = .generic)
    (hpb : opb.attributes.proxy = .generic)
    (harr : (w.graph (.single e)).event? arr_id = some (fBarArriveEvent ta (fixedBarrierInst ta k)))
    (hret : (w.graph (.single e)).event? ret_id = some (fBarReturnEvent tb (fixedBarrierInst tb k)))
    (hlt1 : ia < fixedBarrierInst ta k)
    (hlt2 : fixedBarrierInst tb k < ib)
    (hsw : (w.graph (.single e)).barrierSW w.barriers arr_id ret_id) :
    ∀ j : Fin 4, w.cause (.single e) ⟨5, off + j.val⟩ a_id b_id := by
  let g := w.graph (.single e)
  intro j
  have haxa : g.accessesAddress a_id ((fixedSharedAccess off hoff va).footprint.byteAt j) ⟨5, off + j.val⟩ :=
    f_mk_accessesAddress a_id _ opa hea rfl _ hacca j _
      (f_shared_layoutAt p rfl rfl a_id off hoff hoff4 va j)
  have haxb : g.accessesAddress b_id ((fixedSharedAccess off hoff vb).footprint.byteAt j) ⟨5, off + j.val⟩ :=
    f_mk_accessesAddress b_id _ opb heb rfl _ haccb j _
      (f_shared_layoutAt p rfl rfl b_id off hoff hoff4 vb j)
  have heqaddr : (fixedSharedAccess off hoff va).footprint.byteAt j =
      (fixedSharedAccess off hoff vb).footprint.byteAt j := by
    simp [fixedSharedAccess, Footprint.byteAt]
  rw [← heqaddr] at haxb
  have hpo1 : g.po a_id arr_id := fixed_po_of_inst_lt hea harr rfl rfl rfl hlt1
  have hpo2 : g.po ret_id b_id := fixed_po_of_inst_lt hret heb rfl rfl rfl hlt2
  exact fixed_ordinaryCause_into_wgmma
    (g.generic_cause_from_barrier_chain w.barriers ⟨5, off + j.val⟩ a_id arr_id ret_id b_id _
      haxa haxb ⟨opa, by simp [g, ExecutionGraph.memory?, hea, Event.memory?], hpa⟩
      ⟨opb, by simp [g, ExecutionGraph.memory?, heb, Event.memory?], hpb⟩ hpo1 hsw hpo2)

private theorem fixed_shared_leader_write_unique {p : Params} {initial : InitialMemory}
    {noWrap : ∀ b, p.base b + 256 ≤ 2^64}
    (hdisj : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents)
    (off : Nat) (hoff : off = 0 ∨ off = 4)
    (u : Tid) (hu : u = if off = 0 then ⟨0, by decide⟩ else ⟨32, by decide⟩)
    (w0_id w1_id : Nat)
    (hw0_ev : (w.graph (.single e)).event? w0_id =
      some (fMemStoreEvent u 45 (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0)))
    (hw1_ev : (w.graph (.single e)).event? w1_id =
      some (fMemStoreEvent u 91 (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1)))
    (other : Nat) (i : Fin 4) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes other ⟨5, off + i.val⟩ v) :
    (other = w0_id ∧ v = realBytes .f32 (d u).warpSum0 i) ∨
    (other = w1_id ∧ v = realBytes .f32 (d u).warpSum1 i) := by
  have hu32 : (if u.val < 32 then 0 else 4) = off := by
    subst hu; rcases hoff with rfl | rfl <;> decide
  rcases fixed_writes_cases hdisj d hd other ⟨5, off + i.val⟩ v hw with
    ⟨tw, iw, hlw, hbo, hv, hew⟩ | ⟨_, _, hbo, _⟩ | ⟨tw, iw, hlw, hbo, hv, hew⟩ | ⟨_, _, hbo, _⟩
  · have htwu : tw = u := by
      have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
      have h1 : (if tw.val < 32 then 0 else 4) + iw.val = off + i.val := by
        have := (congrArg PhysicalByte.offset hbo).symm; simpa using this
      have := tw.isLt; have := iw.isLt; have := i.isLt
      apply Fin.ext
      rcases hoff with rfl | rfl
      · simp at hu; subst hu; split_ifs at h1 <;> omega
      · simp at hu; subst hu; split_ifs at h1 <;> omega
    have hiwu : iw = i := by
      have h1 : (if tw.val < 32 then 0 else 4) + iw.val = off + i.val := by
        have := (congrArg PhysicalByte.offset hbo).symm; simpa using this
      subst tw; rw [hu32] at h1; exact Fin.ext (by omega)
    subst tw; subst iw
    have heq : other = w0_id := hc.programPoints other w0_id ⟨thread u, 45, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, hew, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, hw0_ev, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
    exact Or.inl ⟨heq, hv⟩
  · simp at hbo
  · have htwu : tw = u := by
      have hm : tw.val % 32 = 0 := by simpa [isWarpLeaderF] using hlw
      have h1 : (if tw.val < 32 then 0 else 4) + iw.val = off + i.val := by
        have := (congrArg PhysicalByte.offset hbo).symm; simpa using this
      have := tw.isLt; have := iw.isLt; have := i.isLt
      apply Fin.ext
      rcases hoff with rfl | rfl
      · simp at hu; subst hu; split_ifs at h1 <;> omega
      · simp at hu; subst hu; split_ifs at h1 <;> omega
    have hiwu : iw = i := by
      have h1 : (if tw.val < 32 then 0 else 4) + iw.val = off + i.val := by
        have := (congrArg PhysicalByte.offset hbo).symm; simpa using this
      subst tw; rw [hu32] at h1; exact Fin.ext (by omega)
    subst tw; subst iw
    have heq : other = w1_id := hc.programPoints other w1_id ⟨thread u, 91, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, hew, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, hw1_ev, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
    exact Or.inr ⟨heq, hv⟩
  · simp at hbo

theorem fixed_read_round0_shared {p : Params} {initial : InitialMemory}
    {a0 a1 : Tid → ℝ} (hpre : Pre p initial a0 a1) {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p hpre.noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    ∀ t : Tid,
      (d t).s0_0 = (d ⟨0, by decide⟩).warpSum0 ∧
      (d t).s0_1 = (d ⟨32, by decide⟩).warpSum0 := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.aligned hpre.disjoint d hd)
  have hmemArr : ∀ (t : Tid) (k : Fin 4), ∃ id, g.event? id = some (fBarArriveEvent t (fixedBarrierInst t k)) :=
    fun t k => fixed_event_of_thread_mem d hd t _ (fixed_barArrive_mem (d t) k)
  have hmemRet : ∀ (t : Tid) (k : Fin 4), ∃ id, g.event? id = some (fBarReturnEvent t (fixedBarrierInst t k)) :=
    fun t k => fixed_event_of_thread_mem d hd t _ (fixed_barReturn_mem (d t) k)
  choose arrId harr using hmemArr
  choose retId hret using hmemRet
  obtain ⟨_, _, _, hsw⟩ := fixed_barriers_synchronize (hpre := hpre) hc d hd arrId retId harr hret
  have hround0 : ∀ (t : Tid) (off : Nat) (hoff : off < 8) (hoff4 : off + 4 ≤ 8)
      (h04 : off = 0 ∨ off = 4) (inst : Nat) (val : ℝ)
      (hgt49 : fixedBarrierInst t ⟨0, by decide⟩ < inst)
      (hlt57 : inst < fixedBarrierInst t ⟨1, by decide⟩)
      (r_id : Nat) (her : g.event? r_id = some (fMemLoadEvent t inst (fixedSharedAccess off hoff val))),
      val = (d (if off = 0 then ⟨0, by decide⟩ else ⟨32, by decide⟩)).warpSum0 := by
    intro t off hoff hoff4 h04 inst val hgt49 hlt57 r_id her
    let u : Tid := if off = 0 then ⟨0, by decide⟩ else ⟨32, by decide⟩
    have hul : isWarpLeaderF u = true := by dsimp [u]; rcases h04 with rfl | rfl <;> decide
    have hu32 : (if u.val < 32 then 0 else 4) = off := by dsimp [u]; rcases h04 with rfl | rfl <;> decide
    obtain ⟨w0_id, hw0_ev⟩ := fixed_event_of_thread_mem (w := w) d hd u
      (fMemStoreEvent u 45 (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0))
      (by simp [FixedThreadData.threadEvents, hul])
    obtain ⟨w1_id, hw1_ev⟩ := fixed_event_of_thread_mem (w := w) d hd u
      (fMemStoreEvent u 91 (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1))
      (by simp [FixedThreadData.threadEvents, hul])
    have hw0_eq : fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0 =
        fixedSharedAccess off hoff (d u).warpSum0 := by
      dsimp [u]; rcases h04 with rfl | rfl <;> rfl
    have hw1_eq : fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1 =
        fixedSharedAccess off hoff (d u).warpSum1 := by
      dsimp [u]; rcases h04 with rfl | rfl <;> rfl
    have hcw0 : ∀ j : Fin 4, w.cause (.single e) ⟨5, off + j.val⟩ w0_id r_id :=
      f_generic_shared_barrier_cause w0_id r_id (arrId u ⟨0, by decide⟩) (retId t ⟨0, by decide⟩)
        u t 45 inst ⟨0, by decide⟩ off hoff hoff4 (d u).warpSum0 val _ _
        hw0_ev her (Or.inr (by simp [hw0_eq])) (Or.inl rfl) rfl rfl
        (harr u ⟨0, by decide⟩) (hret t ⟨0, by decide⟩)
        (by simp [fixedBarrierInst, hul]) hgt49 (hsw ⟨0, by decide⟩ u t)
    have hcw1 : ∀ j : Fin 4, w.cause (.single e) ⟨5, off + j.val⟩ r_id w1_id :=
      f_generic_shared_barrier_cause r_id w1_id (arrId t ⟨1, by decide⟩) (retId u ⟨1, by decide⟩)
        t u inst 91 ⟨1, by decide⟩ off hoff hoff4 val (d u).warpSum1 _ _
        her hw1_ev (Or.inl rfl) (Or.inr (by simp [hw1_eq])) rfl rfl
        (harr t ⟨1, by decide⟩) (hret u ⟨1, by decide⟩)
        hlt57 (by simp [fixedBarrierInst, hul]) (hsw ⟨1, by decide⟩ t u)
    have hw0_at : ∀ j : Fin 4, g.toByteGraph.writes w0_id ⟨5, off + j.val⟩ (realBytes .f32 (d u).warpSum0 j) := by
      intro j
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw0_ev, fMemStoreEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (fixedSharedAccess _ _ (d u).warpSum0).atPhysical (memory p).layout _ _
      rw [hw0_eq, f_shared_atPhysical_iff p off hoff hoff4]
      exact ⟨j, rfl, rfl⟩
    have hw1_at : ∀ j : Fin 4, g.toByteGraph.writes w1_id ⟨5, off + j.val⟩ (realBytes .f32 (d u).warpSum1 j) := by
      intro j
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw1_ev, fMemStoreEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (fixedSharedAccess _ _ (d u).warpSum1).atPhysical (memory p).layout _ _
      rw [hw1_eq, f_shared_atPhysical_iff p off hoff hoff4]
      exact ⟨j, rfl, rfl⟩
    have hbytes : ∀ i : Fin FloatFormat.f32.bytes,
        realBytes .f32 val i = realBytes .f32 (d u).warpSum0 i := by
      intro i
      let byte : PhysicalByte := ⟨5, off + i.val⟩
      have hread : g.toByteGraph.reads r_id byte (realBytes .f32 val i) := by
        refine ⟨⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
            some (fixedSharedAccess off hoff val), none⟩,
          by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, fMemLoadEvent, Event.memory?],
          _, rfl, ?_⟩
        change (fixedSharedAccess off hoff val).atPhysical (memory p).layout byte (realBytes .f32 val i)
        rw [f_shared_atPhysical_iff p off hoff hoff4]
        exact ⟨i, rfl, rfl⟩
      have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) r_id byte := by
        rintro (⟨z, vz, hwz, hrace, _⟩ | ⟨z1, z2, v1, v2, hw1, hw2, hrace, _⟩)
        · obtain ⟨b', ⟨_, _, hconf⟩, hnot1, hnot2, _⟩ := hrace
          have hrb' : ∃ v, g.toByteGraph.reads r_id b' v := by
            rcases hconf with ⟨⟨_, hw_r⟩, _⟩ | ⟨⟨vr', hr'⟩, _⟩
            · obtain ⟨op', hop', acc', hwr, _⟩ := hw_r
              simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, fMemLoadEvent, Event.memory?] at hop'
              cases hop'; cases hwr
            · exact ⟨vr', hr'⟩
          obtain ⟨vr', hr'⟩ := hrb'
          have hat := f_read_access_bytes_subset r_id (fixedSharedAccess off hoff val) her b' vr' hr'
          rw [f_shared_atPhysical_iff p off hoff hoff4] at hat
          obtain ⟨j, rfl, _⟩ := hat
          rcases fixed_shared_leader_write_unique hpre.disjoint hc d hd off h04 u rfl w0_id w1_id hw0_ev hw1_ev z i vz hwz with
            ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnot2 (hcw0 j)
          · exact hnot1 (hcw1 j)
        · exact fixed_shared_writes_no_race hpre.disjoint hc d hd byte rfl z1 z2 v1 v2 hw1 hw2 hrace
      obtain ⟨s, _, hrf, _⟩ := laws.sources r_id byte ⟨_, hread⟩ huntainted
      have hval := laws.values r_id byte s _ hread huntainted hrf
      cases s with
      | initial =>
        exact False.elim (laws.writeBeforeRead w0_id r_id byte .initial _ (hw0_at i) ⟨_, hread⟩
          (hcw0 i) (laws.coherenceStructure.2.2.2 byte w0_id _ (hw0_at i)) hrf)
      | event other =>
        rcases fixed_shared_leader_write_unique hpre.disjoint hc d hd off h04 u rfl w0_id w1_id hw0_ev hw1_ev other i _ hval with
          ⟨_, hv⟩ | ⟨heq, _⟩
        · exact hv
        · rw [heq] at hrf
          exact False.elim (laws.readBeforeWrite r_id w1_id byte ⟨_, hread⟩ ⟨_, hw1_at i⟩ (hcw1 i) hrf)
    exact represented_real_unique .f32 (realBytes .f32 val) val (d u).warpSum0
      (realBytes_represents .f32 val) hbytes
  intro t
  let d0 := if isWarpLeaderF t then 0 else 5
  constructor
  · obtain ⟨r0, hr0⟩ := fixed_event_of_thread_mem (w := w) d hd t
      (fMemLoadEvent t (51 - d0) (fixedSharedAccess 0 (by decide) (d t).s0_0))
      (by simp [d0, FixedThreadData.threadEvents])
    have := hround0 t 0 (by decide) (by decide) (Or.inl rfl) (51 - d0) (d t).s0_0
      (by simp [d0, fixedBarrierInst]; split_ifs <;> omega)
      (by simp [d0, fixedBarrierInst]; split_ifs <;> omega) r0 hr0
    simpa using this
  · obtain ⟨r1, hr1⟩ := fixed_event_of_thread_mem (w := w) d hd t
      (fMemLoadEvent t (50 - d0) (fixedSharedAccess 4 (by decide) (d t).s0_1))
      (by simp [d0, FixedThreadData.threadEvents])
    have := hround0 t 4 (by decide) (by decide) (Or.inr rfl) (50 - d0) (d t).s0_1
      (by simp [d0, fixedBarrierInst]; split_ifs <;> omega)
      (by simp [d0, fixedBarrierInst]; split_ifs <;> omega) r1 hr1
    simpa using this

theorem fixed_read_round1_shared {p : Params} {initial : InitialMemory}
    {a0 a1 : Tid → ℝ} (hpre : Pre p initial a0 a1) {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p hpre.noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    ∀ t : Tid,
      (d t).s1_0 = (d ⟨0, by decide⟩).warpSum1 ∧
      (d t).s1_1 = (d ⟨32, by decide⟩).warpSum1 := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.aligned hpre.disjoint d hd)
  have hmemArr : ∀ (t : Tid) (k : Fin 4), ∃ id, g.event? id = some (fBarArriveEvent t (fixedBarrierInst t k)) :=
    fun t k => fixed_event_of_thread_mem d hd t _ (fixed_barArrive_mem (d t) k)
  have hmemRet : ∀ (t : Tid) (k : Fin 4), ∃ id, g.event? id = some (fBarReturnEvent t (fixedBarrierInst t k)) :=
    fun t k => fixed_event_of_thread_mem d hd t _ (fixed_barReturn_mem (d t) k)
  choose arrId harr using hmemArr
  choose retId hret using hmemRet
  obtain ⟨_, _, _, hsw⟩ := fixed_barriers_synchronize (hpre := hpre) hc d hd arrId retId harr hret
  have hround1 : ∀ (t : Tid) (off : Nat) (hoff : off < 8) (hoff4 : off + 4 ≤ 8)
      (h04 : off = 0 ∨ off = 4) (inst : Nat) (val : ℝ)
      (hgt93 : fixedBarrierInst t ⟨2, by decide⟩ < inst)
      (r_id : Nat) (her : g.event? r_id = some (fMemLoadEvent t inst (fixedSharedAccess off hoff val))),
      val = (d (if off = 0 then ⟨0, by decide⟩ else ⟨32, by decide⟩)).warpSum1 := by
    intro t off hoff hoff4 h04 inst val hgt93 r_id her
    let u : Tid := if off = 0 then ⟨0, by decide⟩ else ⟨32, by decide⟩
    have hul : isWarpLeaderF u = true := by dsimp [u]; rcases h04 with rfl | rfl <;> decide
    have hu32 : (if u.val < 32 then 0 else 4) = off := by dsimp [u]; rcases h04 with rfl | rfl <;> decide
    obtain ⟨w0_id, hw0_ev⟩ := fixed_event_of_thread_mem (w := w) d hd u
      (fMemStoreEvent u 45 (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0))
      (by simp [FixedThreadData.threadEvents, hul])
    obtain ⟨w1_id, hw1_ev⟩ := fixed_event_of_thread_mem (w := w) d hd u
      (fMemStoreEvent u 91 (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1))
      (by simp [FixedThreadData.threadEvents, hul])
    have hw0_eq : fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0 =
        fixedSharedAccess off hoff (d u).warpSum0 := by
      dsimp [u]; rcases h04 with rfl | rfl <;> rfl
    have hw1_eq : fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1 =
        fixedSharedAccess off hoff (d u).warpSum1 := by
      dsimp [u]; rcases h04 with rfl | rfl <;> rfl
    have hcw0 : ∀ j : Fin 4, w.cause (.single e) ⟨5, off + j.val⟩ w0_id r_id :=
      f_generic_shared_barrier_cause w0_id r_id (arrId u ⟨2, by decide⟩) (retId t ⟨2, by decide⟩)
        u t 45 inst ⟨2, by decide⟩ off hoff hoff4 (d u).warpSum0 val _ _
        hw0_ev her (Or.inr (by simp [hw0_eq])) (Or.inl rfl) rfl rfl
        (harr u ⟨2, by decide⟩) (hret t ⟨2, by decide⟩)
        (by simp [fixedBarrierInst, hul]) hgt93 (hsw ⟨2, by decide⟩ u t)
    have hcw1 : ∀ j : Fin 4, w.cause (.single e) ⟨5, off + j.val⟩ w1_id r_id :=
      f_generic_shared_barrier_cause w1_id r_id (arrId u ⟨2, by decide⟩) (retId t ⟨2, by decide⟩)
        u t 91 inst ⟨2, by decide⟩ off hoff hoff4 (d u).warpSum1 val _ _
        hw1_ev her (Or.inr (by simp [hw1_eq])) (Or.inl rfl) rfl rfl
        (harr u ⟨2, by decide⟩) (hret t ⟨2, by decide⟩)
        (by simp [fixedBarrierInst, hul]) hgt93 (hsw ⟨2, by decide⟩ u t)
    have hw0_at : ∀ j : Fin 4, g.toByteGraph.writes w0_id ⟨5, off + j.val⟩ (realBytes .f32 (d u).warpSum0 j) := by
      intro j
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw0_ev, fMemStoreEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (fixedSharedAccess _ _ (d u).warpSum0).atPhysical (memory p).layout _ _
      rw [hw0_eq, f_shared_atPhysical_iff p off hoff hoff4]
      exact ⟨j, rfl, rfl⟩
    have hw1_at : ∀ j : Fin 4, g.toByteGraph.writes w1_id ⟨5, off + j.val⟩ (realBytes .f32 (d u).warpSum1 j) := by
      intro j
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw1_ev, fMemStoreEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (fixedSharedAccess _ _ (d u).warpSum1).atPhysical (memory p).layout _ _
      rw [hw1_eq, f_shared_atPhysical_iff p off hoff hoff4]
      exact ⟨j, rfl, rfl⟩
    have hbytes : ∀ i : Fin FloatFormat.f32.bytes,
        realBytes .f32 val i = realBytes .f32 (d u).warpSum1 i := by
      intro i
      let byte : PhysicalByte := ⟨5, off + i.val⟩
      have hread : g.toByteGraph.reads r_id byte (realBytes .f32 val i) := by
        refine ⟨⟨.gpuThread (thread t), .load, ⟨.weak, none, .generic⟩,
            some (fixedSharedAccess off hoff val), none⟩,
          by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, fMemLoadEvent, Event.memory?],
          _, rfl, ?_⟩
        change (fixedSharedAccess off hoff val).atPhysical (memory p).layout byte (realBytes .f32 val i)
        rw [f_shared_atPhysical_iff p off hoff hoff4]
        exact ⟨i, rfl, rfl⟩
      have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) r_id byte := by
        rintro (⟨z, vz, hwz, hrace, _⟩ | ⟨z1, z2, v1, v2, hw1, hw2, hrace, _⟩)
        · obtain ⟨b', ⟨_, _, hconf⟩, _, hnot2, _⟩ := hrace
          have hrb' : ∃ v, g.toByteGraph.reads r_id b' v := by
            rcases hconf with ⟨⟨_, hw_r⟩, _⟩ | ⟨⟨vr', hr'⟩, _⟩
            · obtain ⟨op', hop', acc', hwr, _⟩ := hw_r
              simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, fMemLoadEvent, Event.memory?] at hop'
              cases hop'; cases hwr
            · exact ⟨vr', hr'⟩
          obtain ⟨vr', hr'⟩ := hrb'
          have hat := f_read_access_bytes_subset r_id (fixedSharedAccess off hoff val) her b' vr' hr'
          rw [f_shared_atPhysical_iff p off hoff hoff4] at hat
          obtain ⟨j, rfl, _⟩ := hat
          rcases fixed_shared_leader_write_unique hpre.disjoint hc d hd off h04 u rfl w0_id w1_id hw0_ev hw1_ev z i vz hwz with
            ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hnot2 (hcw0 j)
          · exact hnot2 (hcw1 j)
        · exact fixed_shared_writes_no_race hpre.disjoint hc d hd byte rfl z1 z2 v1 v2 hw1 hw2 hrace
      have hlatest : ∀ source, g.toByteGraph.sourceExists byte source →
          source = .event w1_id ∨ g.toByteGraph.co byte source (.event w1_id) := by
        intro source hsrc
        cases source with
        | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte w1_id _ (hw1_at i))
        | event other =>
          obtain ⟨vw, hww⟩ := hsrc
          rcases fixed_shared_leader_write_unique hpre.disjoint hc d hd off h04 u rfl w0_id w1_id hw0_ev hw1_ev other i vw hww with
            ⟨heq0, _⟩ | ⟨heq1, _⟩
          · have hax0 : g.accessesAddress w0_id ((fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0).footprint.byteAt ⟨i.val, i.isLt⟩) byte := by
              rcases h04 with rfl | rfl
              · exact f_mk_accessesAddress w0_id _ _ hw0_ev (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) ⟨i.val, i.isLt⟩ byte
                  (f_shared_layoutAt p rfl rfl w0_id 0 (by decide) (by decide) (d u).warpSum0 ⟨i.val, i.isLt⟩)
              · exact f_mk_accessesAddress w0_id _ _ hw0_ev (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) ⟨i.val, i.isLt⟩ byte
                  (f_shared_layoutAt p rfl rfl w0_id 4 (by decide) (by decide) (d u).warpSum0 ⟨i.val, i.isLt⟩)
            have hax1 : g.accessesAddress w1_id ((fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1).footprint.byteAt ⟨i.val, i.isLt⟩) byte := by
              rcases h04 with rfl | rfl
              · exact f_mk_accessesAddress w1_id _ _ hw1_ev (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) ⟨i.val, i.isLt⟩ byte
                  (f_shared_layoutAt p rfl rfl w1_id 0 (by decide) (by decide) (d u).warpSum1 ⟨i.val, i.isLt⟩)
              · exact f_mk_accessesAddress w1_id _ _ hw1_ev (by simp [fMemStoreEvent, Event.memory?]; rfl) _ (Or.inr rfl) ⟨i.val, i.isLt⟩ byte
                  (f_shared_layoutAt p rfl rfl w1_id 4 (by decide) (by decide) (d u).warpSum1 ⟨i.val, i.isLt⟩)
            have heqaddr : (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum0).footprint.byteAt ⟨i.val, i.isLt⟩ =
                (fixedSharedAccess (if u.val < 32 then 0 else 4) (by split_ifs <;> omega) (d u).warpSum1).footprint.byteAt ⟨i.val, i.isLt⟩ := by
              simp [fixedSharedAccess, Footprint.byteAt]
            rw [← heqaddr] at hax1
            have hcta : g.sameCTA w0_id w1_id := ⟨_, _, thread u, thread u, hw0_ev, hw1_ev,
              by simp [fMemStoreEvent, EventOrigin.participant], by simp [fMemStoreEvent, EventOrigin.participant], rfl⟩
            have hpo01 : g.po w0_id w1_id := fixed_po_of_inst_lt hw0_ev hw1_ev rfl rfl rfl (by show 45 < 91; decide)
            have hcause01 : w.cause (.single e) byte w0_id w1_id :=
              fixed_ordinaryCause_into_wgmma (Or.inl (Or.inl (Or.inl ⟨_, _, .generic, .generic, hax0, hax1,
                ⟨_, by simp [g, ExecutionGraph.memory?, hw0_ev, fMemStoreEvent, Event.memory?]; rfl, rfl⟩,
                ⟨_, by simp [g, ExecutionGraph.memory?, hw1_ev, fMemStoreEvent, Event.memory?]; rfl, rfl⟩,
                Or.inr (Or.inl ⟨rfl, rfl, hcta, Rel.TC.edge (Or.inl hpo01)⟩)⟩)))
            rw [heq0]
            exact Or.inr (laws.coherence w0_id w1_id byte _ _ (hw0_at i) (hw1_at i) hcause01)
          · exact Or.inl (congrArg WriteSource.event heq1)
      exact ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
        laws.sources laws.values laws.writeBeforeRead r_id w1_id byte (realBytes .f32 val i)
        (realBytes .f32 (d u).warpSum1 i) hread huntainted (hw1_at i)
        (fun vw hww => (fixed_shared_leader_write_unique hpre.disjoint hc d hd off h04 u rfl w0_id w1_id hw0_ev hw1_ev w1_id i vw hww).elim
          (fun h => False.elim (by
            have h01 := hw0_ev
            rw [← h.1, hw1_ev] at h01
            simp [fMemStoreEvent] at h01))
          (fun h => h.2))
        (hcw1 i) hlatest
    exact represented_real_unique .f32 (realBytes .f32 val) val (d u).warpSum1
      (realBytes_represents .f32 val) hbytes
  intro t
  let d1 := if isWarpLeaderF t then 0 else 10
  constructor
  · obtain ⟨r0, hr0⟩ := fixed_event_of_thread_mem (w := w) d hd t
      (fMemLoadEvent t (95 - d1) (fixedSharedAccess 0 (by decide) (d t).s1_0))
      (by simp [d1, FixedThreadData.threadEvents])
    have := hround1 t 0 (by decide) (by decide) (Or.inl rfl) (95 - d1) (d t).s1_0
      (by simp [d1, fixedBarrierInst]; split_ifs <;> omega) r0 hr0
    simpa using this
  · obtain ⟨r1, hr1⟩ := fixed_event_of_thread_mem (w := w) d hd t
      (fMemLoadEvent t (94 - d1) (fixedSharedAccess 4 (by decide) (d t).s1_1))
      (by simp [d1, FixedThreadData.threadEvents])
    have := hround1 t 4 (by decide) (by decide) (Or.inr rfl) (94 - d1) (d t).s1_1
      (by simp [d1, fixedBarrierInst]; split_ifs <;> omega) r1 hr1
    simpa using this

-- ============================================================================
-- 6. Global Output Observer Soundness (out0, out1)
-- ============================================================================

theorem fixed_observer_outputs {p : Params} {initial : InitialMemory}
    {a0 a1 : Tid → ℝ} (hpre : Pre p initial a0 a1) {profile : MachineProfile}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    (d : (t : Tid) → FixedThreadData p hpre.noWrap t)
    (hd : ∀ t : Tid, e.execution.threadEvents (coord t) = (d t).threadEvents) :
    (∀ (t : Tid) (i : Fin 4), e.observe ⟨2, 4 * t.val + i.val⟩ = realBytes .f32 (d t).sh0_out i) ∧
    (∀ (t : Tid) (i : Fin 4), e.observe ⟨3, 4 * t.val + i.val⟩ = realBytes .f32 (d t).sh1_out i) := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.aligned hpre.disjoint d hd)
  have observeBuf : ∀ (buf : Buffer) (hbuf : buf = .out0 ∨ buf = .out1)
      (instFn : Tid → Nat) (outVal : Tid → ℝ) (t : Tid) (i : Fin 4)
      (hev_w : ∀ t' : Tid, ∃ w_id, g.event? w_id =
        some (fMemStoreEvent t' (instFn t') (fixedGlobalAccess p buf t' (hpre.noWrap buf) (outVal t'))))
      (hw_cases : ∀ other (tw : Tid) (iw : Fin 4) v,
        g.toByteGraph.writes other ⟨buf.alloc, 4 * tw.val + iw.val⟩ v →
        ∃ t' : Tid, ∃ i' : Fin 4,
          ⟨buf.alloc, 4 * tw.val + iw.val⟩ = (⟨buf.alloc, 4 * t'.val + i'.val⟩ : PhysicalByte) ∧
          v = realBytes .f32 (outVal t') i' ∧
          g.event? other = some (fMemStoreEvent t' (instFn t') (fixedGlobalAccess p buf t' (hpre.noWrap buf) (outVal t')))),
      e.observe ⟨buf.alloc, 4 * t.val + i.val⟩ = realBytes .f32 (outVal t) i := by
    intro buf hbuf instFn outVal t i hev_w hw_cases
    let byte : PhysicalByte := ⟨buf.alloc, 4 * t.val + i.val⟩
    let addr : ByteAddress := ⟨.global 0, BitVec.ofNat 64 (p.base buf + (4 * t.val + i.val))⟩
    have hlt256 : 4 * t.val + i.val < 256 := by have := t.isLt; have := i.isLt; omega
    have hlay : (memory p).layout addr = some byte :=
      memory_global_buffer p hpre.noWrap hpre.disjoint buf (4 * t.val + i.val) hlt256
    have hcover := e.domain.covers geometry.launch.device addr.offset byte hlay
    obtain ⟨site, hs, hphys⟩ := List.mem_map.mp hcover
    have hmem_obs : observerEvent geometry.launch site (e.observed site.physical) ∈ e.observerEvents :=
      List.mem_map.mpr ⟨site, hs, rfl⟩
    have hmem_g : observerEvent geometry.launch site (e.observed site.physical) ∈ g.events :=
      (fixed_graph_events_mem d hd _).mpr (Or.inr (Or.inr (Or.inr hmem_obs)))
    obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
    obtain ⟨op_r, acc_r, hm_r, hreadSlot, hphysRead⟩ := e.observer_reads_site site hs
    have hread : g.toByteGraph.reads rid byte (e.observed byte) := by
      refine ⟨op_r, ?_, acc_r, hreadSlot, ?_⟩
      · simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, ExecutionGraph.event?, her, Option.bind_some]
        exact hm_r
      · simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.layoutAt]
        change acc_r.atPhysical (memory p).layout byte (e.observed byte)
        rw [← hphys]
        exact hphysRead
    obtain ⟨wid, hew⟩ := hev_w t
    have hwrite : g.toByteGraph.writes wid byte (realBytes .f32 (outVal t) i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hew, fMemStoreEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (fixedGlobalAccess p buf t (hpre.noWrap buf) (outVal t)).atPhysical (memory p).layout byte _
      rw [f_global_atPhysical_iff p hpre.noWrap hpre.disjoint buf]
      exact ⟨i, rfl, rfl⟩
    have hunique : ∀ other written, g.toByteGraph.writes other byte written →
        other = wid ∧ written = realBytes .f32 (outVal t) i := by
      intro other written hwo
      obtain ⟨t', i', hbeq, hv, heo⟩ := hw_cases other t i written hwo
      have h1 : 4 * t.val + i.val = 4 * t'.val + i'.val := by
        have := congrArg PhysicalByte.offset hbeq; simpa using this
      have := i.isLt; have := i'.isLt
      have hteq : t' = t := Fin.ext (by omega)
      have hieq : i' = i := Fin.ext (by omega)
      subst t'; subst i'
      have heqid : other = wid := hc.programPoints other wid ⟨thread t, instFn t, 0, 0⟩
        (by simp [g, ExecutionGraph.programPoint, heo, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
        (by simp [g, ExecutionGraph.programPoint, hew, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      exact ⟨heqid, hv⟩
    have hfree := fixed_observer_operation_no_race hpre.disjoint d hd rid site hs her
    have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
      rintro (⟨w', vw', _, hrace, _⟩ | ⟨w1, w2, v1, v2, hw1, hw2, hrace, _⟩)
      · exact (hfree w').1 hrace
      · obtain ⟨_, hconf, _⟩ := hrace
        have heq := (hunique w1 v1 hw1).1.trans (hunique w2 v2 hw2).1.symm
        exact hconf.1 heq
    have hvis : w.cause (.single e) byte wid rid := by
      have hws : g.toByteGraph.writes wid site.physical (realBytes .f32 (outVal t) i) := by
        simpa only [hphys] using hwrite
      have hc0 := fixed_write_cause_to_observer hpre.disjoint d hd rid wid site hs her _ hws
      simpa only [hphys] using hc0
    have hlatest : ∀ source, g.toByteGraph.sourceExists byte source →
        source = .event wid ∨ g.toByteGraph.co byte source (.event wid) := by
      intro source hsrc
      cases source with
      | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte wid _ hwrite)
      | event other =>
        obtain ⟨vw, hww⟩ := hsrc
        exact Or.inl (congrArg WriteSource.event (hunique other vw hww).1)
    have hv := ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
      laws.sources laws.values laws.writeBeforeRead rid wid byte (e.observed byte)
      (realBytes .f32 (outVal t) i) hread huntainted hwrite (fun written h => (hunique wid written h).2)
      hvis hlatest
    exact (e.observe_allocated geometry.launch.device addr.offset byte hlay).trans hv
  constructor
  · intro t i
    exact observeBuf .out0 (Or.inl rfl) (fun t => 62 - if isWarpLeaderF t then 0 else 5) (fun t => (d t).sh0_out) t i
      (fun t' => fixed_event_of_thread_mem (w := w) d hd t' _ (by simp [FixedThreadData.threadEvents]))
      (fun other tw iw v hw => by
        rcases fixed_writes_cases hpre.disjoint d hd other ⟨Buffer.out0.alloc, 4 * tw.val + iw.val⟩ v hw with
          ⟨_, _, _, hb, _⟩ | ⟨t', i', hb, hv, heo⟩ | ⟨_, _, _, hb, _⟩ | ⟨_, _, hb, _⟩
        · simp [Buffer.alloc] at hb
        · exact ⟨t', i', hb, hv, heo⟩
        · simp [Buffer.alloc] at hb
        · simp [Buffer.alloc] at hb)
  · intro t i
    exact observeBuf .out1 (Or.inr rfl) (fun t => 107 - if isWarpLeaderF t then 0 else 10) (fun t => (d t).sh1_out) t i
      (fun t' => fixed_event_of_thread_mem (w := w) d hd t' _ (by simp [FixedThreadData.threadEvents]))
      (fun other tw iw v hw => by
        rcases fixed_writes_cases hpre.disjoint d hd other ⟨Buffer.out1.alloc, 4 * tw.val + iw.val⟩ v hw with
          ⟨_, _, _, hb, _⟩ | ⟨_, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨t', i', hb, hv, heo⟩
        · simp [Buffer.alloc] at hb
        · simp [Buffer.alloc] at hb
        · simp [Buffer.alloc] at hb
        · exact ⟨t', i', hb, hv, heo⟩)

end Cutlass.Bug0007CtaReduce