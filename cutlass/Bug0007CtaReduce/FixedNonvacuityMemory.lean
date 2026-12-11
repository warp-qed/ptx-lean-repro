import cutlass.Bug0007CtaReduce.FixedNonvacuityOrder

namespace Cutlass.Bug0007CtaReduce
open PTX.Model
set_option maxHeartbeats 400000
set_option maxRecDepth 32768

-- ============================================================================
-- 6. Write/read classification, rf/co totality, and MemoryAxioms
-- ============================================================================

section WitnessMemory
variable {p : Params} {initial : InitialMemory} {a0 a1 : Tid → ℝ}
    {hpre : Pre p initial a0 a1} {profile : MachineProfile}

private theorem access_atPhysical_iff {Byte : Type} (layout : Layout) (acc : MemoryAccess Byte)
    (byte : PhysicalByte) (v : Byte) :
    acc.atPhysical layout byte v ↔
      ∃ i : Fin acc.footprint.size, layout (acc.footprint.byteAt i) = some byte ∧ acc.payload i = v := by
  constructor
  · rintro ⟨⟨sp, off⟩, ha, hlay⟩
    unfold MemoryAccess.atAddress at ha
    split_ifs at ha with hc
    simp only [Option.some.injEq] at ha
    have hsp : acc.footprint.space = sp := hc.1.symm
    have h0 : acc.footprint.base.toNat ≤ off.toNat := hc.2.1
    have h1 : off.toNat < acc.footprint.base.toNat + acc.footprint.size := hc.2.2
    let i : Fin acc.footprint.size := ⟨off.toNat - acc.footprint.base.toNat, by omega⟩
    have hbyteAt : acc.footprint.byteAt i = ⟨sp, off⟩ := by
      have hnat : acc.footprint.base.toNat + i.val = off.toNat := by dsimp [i]; omega
      have hoff : BitVec.ofNat 64 (acc.footprint.base.toNat + i.val) = off := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        rw [hnat]
        exact Nat.mod_eq_of_lt off.isLt
      simp only [Footprint.byteAt, hsp, hoff]
    exact ⟨i, by rw [hbyteAt]; exact hlay, ha⟩
  · rintro ⟨i, hlay, rfl⟩
    exact ⟨acc.footprint.byteAt i, acc.atAddress_byteAt i, hlay⟩

private theorem fixed_global_layout (p : Params) (b : Buffer) (t : Tid) (hb : p.base b + 256 ≤ 2^64)
    (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    (x : ℝ) (i : Fin 4) :
    (memory p).layout ((fixedGlobalAccess p b t hb x).footprint.byteAt i) =
      some ⟨b.alloc, 4 * t.val + i.val⟩ := by
  have ht := t.isLt; have hi := i.isLt
  have hoff : 4 * t.val + i.val < 256 := by omega
  have h1 : (p.base b + 4 * t.val) % 2^64 = p.base b + 4 * t.val := Nat.mod_eq_of_lt (by omega)
  change (memory p).layout ⟨.global 0, BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base b + 4 * t.val)).toNat + i.val)⟩ =
    some ⟨b.alloc, 4 * t.val + i.val⟩
  simp only [BitVec.toNat_ofNat]
  rw [show (p.base b + 4 * t.val) % 2^64 + i.val = p.base b + (4 * t.val + i.val) by rw [h1]; omega]
  exact memory_global_buffer p noWrap disjoint b (4 * t.val + i.val) hoff

private theorem fixed_shared_layout (p : Params) (off : Nat) (hoff : off + 4 ≤ 8) (x : ℝ) (i : Fin 4) :
    (memory p).layout ((fixedSharedAccess off (by omega) x).footprint.byteAt i) = some ⟨5, off + i.val⟩ := by
  have hi := i.isLt
  have h1 : off % 2^64 = off := Nat.mod_eq_of_lt (by omega)
  have h2 : (off + i.val) % 2^64 = off + i.val := Nat.mod_eq_of_lt (by omega)
  change (memory p).layout ⟨.shared cta0, BitVec.ofNat 64 ((BitVec.ofNat 64 off).toNat + i.val)⟩ =
    some ⟨5, off + i.val⟩
  simp only [memory, BitVec.toNat_ofNat, h1, h2]
  simp [show off + i.val < 8 by omega]

private theorem fixed_shared_layoutAt (id : Nat) (off : Nat) (hoff : off + 4 ≤ 8) (x : ℝ) (i : Fin 4) :
    (fixedGraph p initial a0 a1 hpre profile).layoutAt id
      ((fixedSharedAccess off (by omega) x).footprint.byteAt i) = some ⟨5, off + i.val⟩ :=
  fixed_shared_layout p off hoff x i

private theorem fixed_param_layout (p : Params) (slot : Fin 4) (i : Fin 8) :
    (memory p).layout ((fixedParamAccess p slot).footprint.byteAt i) =
      some ⟨4, 8 * slot.val + i.val⟩ := by
  have hs := slot.isLt; have hi := i.isLt
  have h1 : (parameterOffset slot).toNat = 8 * slot.val := parameterOffset_nat slot
  have h2 : (8 * slot.val + i.val) % 2^64 = 8 * slot.val + i.val := Nat.mod_eq_of_lt (by omega)
  change (memory p).layout ⟨.kernelParam 0 0, BitVec.ofNat 64 ((parameterOffset slot).toNat + i.val)⟩ =
    some ⟨4, 8 * slot.val + i.val⟩
  simp only [memory, BitVec.toNat_ofNat, h1, h2]
  simp [show 8 * slot.val + i.val < 32 by omega]

private theorem fixed_shared_atPhysical_iff (p : Params) (off : Nat) (hoff : off + 4 ≤ 8) (x : ℝ)
    (byte : PhysicalByte) (v : SymbolicByte) :
    (fixedSharedAccess off (by omega) x).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨5, off + i.val⟩ ∧ v = realBytes .f32 x i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, rfl⟩
    rw [fixed_shared_layout p off hoff x i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, fixed_shared_layout p off hoff x i, rfl⟩

private theorem fixed_global_atPhysical_iff (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 256 ≤ p.base last ∨ p.base last + 256 ≤ p.base first)
    (b : Buffer) (t : Tid) (hb : p.base b + 256 ≤ 2^64) (x : ℝ)
    (byte : PhysicalByte) (v : SymbolicByte) :
    (fixedGlobalAccess p b t hb x).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨b.alloc, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 x i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, rfl⟩
    rw [fixed_global_layout p b t hb noWrap disjoint x i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, fixed_global_layout p b t hb noWrap disjoint x i, rfl⟩

private theorem fixed_param_atPhysical_iff (p : Params) (slot : Fin 4) (byte : PhysicalByte) (v : SymbolicByte) :
    (fixedParamAccess p slot).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 8, byte = ⟨4, 8 * slot.val + i.val⟩ ∧ v = integerBytes 8 (parameterPointer p slot.val) i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, rfl⟩
    rw [fixed_param_layout p slot i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, fixed_param_layout p slot i, rfl⟩

def fWriteSpec (p : Params) (noWrap : ∀ b, p.base b + 256 ≤ 2^64) (a0 a1 : Tid → ℝ)
    (base : ExecutionGraph SymbolicByte) (w : Nat) (byte : PhysicalByte) (v : SymbolicByte) : Prop :=
  (∃ (t : Tid) (i : Fin 4), isWarpLeaderF t = true ∧
    base.event? w = some (fMemStoreEvent t 45
      (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (fStage5 a0 (tidWarp t) (tidLane t)))) ∧
    byte = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧
    v = realBytes .f32 (fStage5 a0 (tidWarp t) (tidLane t)) i ∧
    fIdRank base w = 145) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b1 := if isWarpLeaderF t then 57 else 52
    base.event? w = some (fMemStoreEvent t (b1 + 5) (fixedGlobalAccess p .out0 t (noWrap .out0) (ctaSum a0))) ∧
    byte = ⟨2, 4 * t.val + i.val⟩ ∧
    v = realBytes .f32 (ctaSum a0) i ∧
    fIdRank base w = 900 + (b1 + 5)) ∨
  (∃ (t : Tid) (i : Fin 4), isWarpLeaderF t = true ∧
    base.event? w = some (fMemStoreEvent t 91
      (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) (fStage5 a1 (tidWarp t) (tidLane t)))) ∧
    byte = ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ ∧
    v = realBytes .f32 (fStage5 a1 (tidWarp t) (tidLane t)) i ∧
    fIdRank base w = 991) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b3 := if isWarpLeaderF t then 103 else 93
    base.event? w = some (fMemStoreEvent t (b3 + 4) (fixedGlobalAccess p .out1 t (noWrap .out1) (ctaSum a1))) ∧
    byte = ⟨3, 4 * t.val + i.val⟩ ∧
    v = realBytes .f32 (ctaSum a1) i ∧
    fIdRank base w = 1700 + (b3 + 4))

theorem fixed_writes_cases {w : Nat} {byte : PhysicalByte} {v : SymbolicByte}
    (hw : (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w byte v) :
    fWriteSpec p hpre.noWrap a0 a1 (fixedBaseGraph p initial a0 a1 hpre profile) w byte v := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? w with
  | none => simp [he] at hop
  | some ev =>
    simp only [he, Option.bind_some] at hop
    have hmem := (fixedObserved_events_mem ev).mp (List.mem_of_getElem? he)
    rcases hmem with rfl | ⟨t, ht⟩ | rfl | hobs
    · simp [Event.memory?] at hop
    · simp only [fixedThreadEventList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hst0) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | hst1) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      all_goals
        try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst0 <;> subst hst0)
        try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst1 <;> subst hst1)
        first
        | (simp [Event.memory?, fStartEvent, fShflBflyEvent, fShflIdxEvent,
            fBarArriveEvent, fBarReturnEvent, fExitEvent] at hop; done)
        | (simp [Event.memory?, fMemLoadEvent] at hop; rw [← hop] at hacc; cases hacc; done)
        | skip
      · -- R0 st.shared
        simp only [Event.memory?, fMemStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedSharedAccess (if t.val < 32 then 0 else 4) _ _).atPhysical (memory p).layout byte v at hat
        rw [fixed_shared_atPhysical_iff p _ (by split_ifs <;> omega)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w = 145 := by
          simp [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from he,
            fixedEvRank, fMemStoreEvent, fPointLeader_thread, hl]
        exact Or.inl ⟨t, i, hl, he, rfl, rfl, hrk⟩
      · -- st.global out0
        simp only [Event.memory?, fMemStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedGlobalAccess p .out0 t (hpre.noWrap .out0) _).atPhysical (memory p).layout byte v at hat
        rw [fixed_global_atPhysical_iff p hpre.noWrap hpre.disjoint] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w =
            900 + ((if isWarpLeaderF t then 57 else 52) + 5) := by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from he,
            fixedEvRank, fMemStoreEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']
        exact Or.inr (Or.inl ⟨t, i, he, rfl, by simp [fixedForwardData], hrk⟩)
      · -- R1 st.shared
        simp only [Event.memory?, fMemStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedSharedAccess (if t.val < 32 then 0 else 4) _ _).atPhysical (memory p).layout byte v at hat
        rw [fixed_shared_atPhysical_iff p _ (by split_ifs <;> omega)] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w = 991 := by
          simp [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from he,
            fixedEvRank, fMemStoreEvent, fPointLeader_thread, hl]
        exact Or.inr (Or.inr (Or.inl ⟨t, i, hl, he, rfl, rfl, hrk⟩))
      · -- st.global out1
        simp only [Event.memory?, fMemStoreEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedGlobalAccess p .out1 t (hpre.noWrap .out1) _).atPhysical (memory p).layout byte v at hat
        rw [fixed_global_atPhysical_iff p hpre.noWrap hpre.disjoint] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        have hrk : fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w =
            1700 + ((if isWarpLeaderF t then 103 else 93) + 4) := by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from he,
            fixedEvRank, fMemStoreEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']
        exact Or.inr (Or.inr (Or.inr ⟨t, i, he, rfl, by simp [fixedForwardData], hrk⟩))
    · simp [Event.memory?] at hop
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      rcases hobs with ⟨_, _, rfl⟩
      simp [observerEvent, Event.memory?] at hop
      rw [← hop] at hacc; cases hacc

private theorem fixed_shared_byte_unique (t1 t2 : Tid) (i1 i2 : Fin 4)
    (hl1 : isWarpLeaderF t1 = true) (hl2 : isWarpLeaderF t2 = true)
    (h : (⟨5, (if t1.val < 32 then 0 else 4) + i1.val⟩ : PhysicalByte) =
         ⟨5, (if t2.val < 32 then 0 else 4) + i2.val⟩) :
    t1 = t2 ∧ i1 = i2 := by
  have hm1 : t1.val % 32 = 0 := by simpa [isWarpLeaderF] using hl1
  have hm2 : t2.val % 32 = 0 := by simpa [isWarpLeaderF] using hl2
  have h1 := t1.isLt; have h2 := t2.isLt; have hi1 := i1.isLt; have hi2 := i2.isLt
  simp only [PhysicalByte.mk.injEq] at h
  have hoff := h.2
  have ht : t1.val = t2.val := by split_ifs at hoff <;> omega
  have hi : i1.val = i2.val := by split_ifs at hoff <;> omega
  exact ⟨Fin.ext ht, Fin.ext hi⟩

private theorem fixed_mk_accessesAddress {g : ExecutionGraph SymbolicByte}
    (id : Nat) (ev : Event SymbolicByte) (m : MemoryOperation SymbolicByte)
    (he : g.event? id = some ev) (hm : ev.memory? = some m)
    (acc : MemoryAccess SymbolicByte) (hacc : m.read = some acc ∨ m.write = some acc)
    (i : Fin acc.footprint.size) (byte : PhysicalByte)
    (hlay : g.layoutAt id (acc.footprint.byteAt i) = some byte) :
    g.accessesAddress id (acc.footprint.byteAt i) byte :=
  ⟨hlay, m, acc, by simp [ExecutionGraph.memory?, he, hm], hacc, acc.footprint.at_mem i⟩

private theorem fixed_mk_sameAddress_cause (w1 w2 : Nat) (byte : PhysicalByte) (addr : ByteAddress)
    (hax : (fixedGraph p initial a0 a1 hpre profile).accessesAddress w1 addr byte)
    (hay : (fixedGraph p initial a0 a1 hpre profile).accessesAddress w2 addr byte)
    (hpx : (fixedGraph p initial a0 a1 hpre profile).memoryProxy w1 .generic)
    (hpy : (fixedGraph p initial a0 a1 hpre profile).memoryProxy w2 .generic)
    (hpo : (fixedGraph p initial a0 a1 hpre profile).po w1 w2) :
    (fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile) byte w1 w2 := by
  let g := fixedGraph p initial a0 a1 hpre profile
  have hcta : g.sameCTA w1 w2 := by
    obtain ⟨px, py, hpx', hpy', hbef⟩ := hpo
    simp only [ExecutionGraph.programPoint] at hpx' hpy'
    cases h1 : (fixedGraph p initial a0 a1 hpre profile).event? w1 with
    | none => simp [h1] at hpx'
    | some e1 =>
      cases h2 : (fixedGraph p initial a0 a1 hpre profile).event? w2 with
      | none => simp [h2] at hpy'
      | some e2 =>
        simp only [h1, h2, Option.bind_some, Event.programPoint] at hpx' hpy'
        cases ho1 : e1.origin with
        | program p1 =>
          cases ho2 : e2.origin with
          | program p2 =>
            simp only [ho1, ho2, EventOrigin.programPoint, Option.some.injEq] at hpx' hpy'
            subst p1; subst p2
            exact ⟨e1, e2, px.thread, py.thread, h1, h2, by simp [ho1, EventOrigin.participant],
              by simp [ho2, EventOrigin.participant], congrArg ThreadId.cta hbef.1⟩
          | _ => simp [ho2, EventOrigin.programPoint] at hpy'
        | _ => simp [ho1, EventOrigin.programPoint] at hpx'
  have hbase : (fixedWitness p initial a0 a1 hpre profile).base (fixedObserved p initial a0 a1 hpre profile) w1 w2 :=
    ExecutionGraph.po_into_wgmma_base g _ _ hpo
  change g.wgmmaAwareCause (fixedWitness p initial a0 a1 hpre profile).barriers
    (fixedWitness p initial a0 a1 hpre profile).mbarriers byte w1 w2
  rw [ExecutionGraph.wgmmaAwareCause_iff_without_completions g _ _ fixed_no_mbarrier fixed_no_asyncWait]
  exact Or.inl (Or.inl (Or.inl ⟨addr, addr, .generic, .generic, hax, hay, hpx, hpy,
    Or.inr (Or.inl ⟨rfl, rfl, hcta, hbase⟩)⟩))

theorem fixed_same_byte_writes_info {w1 w2 : Nat} {byte : PhysicalByte} {v1 v2 : SymbolicByte}
    (hw1 : (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w1 byte v1)
    (hw2 : (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w2 byte v2)
    (hne : w1 ≠ w2) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w1 ≠
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w2 ∧
    ((fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile) byte w1 w2 ∨
     (fixedWitness p initial a0 a1 hpre profile).cause (fixedObserved p initial a0 a1 hpre profile) byte w2 w1) := by
  let g := fixedGraph p initial a0 a1 hpre profile
  rcases fixed_writes_cases hw1 with
    ⟨t1, i1, hl1, he1, hb1, _, hrk1⟩ | ⟨t1, i1, he1, hb1, _, hrk1⟩ |
    ⟨t1, i1, hl1, he1, hb1, _, hrk1⟩ | ⟨t1, i1, he1, hb1, _, hrk1⟩ <;>
  rcases fixed_writes_cases hw2 with
    ⟨t2, i2, hl2, he2, hb2, _, hrk2⟩ | ⟨t2, i2, he2, hb2, _, hrk2⟩ |
    ⟨t2, i2, hl2, he2, hb2, _, hrk2⟩ | ⟨t2, i2, he2, hb2, _, hrk2⟩
  all_goals try (have hbeq := hb1.symm.trans hb2; simp at hbeq)
  · obtain ⟨rfl, rfl⟩ := fixed_shared_byte_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    exact False.elim (hne (fixed_programPoints p initial a0 a1 hpre profile w1 w2 ⟨thread t1, 45, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  · obtain ⟨rfl, rfl⟩ := fixed_shared_byte_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    refine ⟨by omega, Or.inl ?_⟩
    have hpo : g.po w1 w2 := ⟨⟨thread t1, 45, 0, 0⟩, ⟨thread t1, 91, 0, 0⟩,
      by simp [g, ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint],
      by simp [g, ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint],
      ⟨rfl, Or.inl (by decide : 45 < 91)⟩⟩
    let off := if t1.val < 32 then 0 else 4
    have hoff : off < 8 := by dsimp [off]; split_ifs <;> decide
    have hoff4 : off + 4 ≤ 8 := by dsimp [off]; split_ifs <;> decide
    let acc1 := fixedSharedAccess off hoff (fStage5 a0 (tidWarp t1) (tidLane t1))
    let acc2 := fixedSharedAccess off hoff (fStage5 a1 (tidWarp t1) (tidLane t1))
    have hax1 : g.accessesAddress w1 (acc1.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      fixed_mk_accessesAddress w1 _ ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc1⟩
        he1 (by simp [fMemStoreEvent, Event.memory?, acc1, off]) acc1 (Or.inr rfl) i1 _
        (fixed_shared_layoutAt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) w1 off hoff4 _ i1)
    have hax2 : g.accessesAddress w2 (acc2.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      fixed_mk_accessesAddress w2 _ ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc2⟩
        he2 (by simp [fMemStoreEvent, Event.memory?, acc2, off]) acc2 (Or.inr rfl) i1 _
        (fixed_shared_layoutAt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) w2 off hoff4 _ i1)
    have heqaddr : acc1.footprint.byteAt i1 = acc2.footprint.byteAt i1 := by
      simp [acc1, acc2, fixedSharedAccess, Footprint.byteAt]
    rw [← heqaddr] at hax2
    rw [hb1]
    exact fixed_mk_sameAddress_cause w1 w2 _ _ hax1 hax2
      ⟨_, by simp [ExecutionGraph.memory?, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.memory?]; rfl, rfl⟩
      ⟨_, by simp [ExecutionGraph.memory?, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.memory?]; rfl, rfl⟩ hpo
  · have hbeq := hb1.symm.trans hb2
    simp only [PhysicalByte.mk.injEq, true_and] at hbeq
    have hi1 := i1.isLt; have hi2 := i2.isLt
    have ht : t1 = t2 := Fin.ext (by omega)
    subst t2
    exact False.elim (hne (fixed_programPoints p initial a0 a1 hpre profile w1 w2
      ⟨thread t1, (if isWarpLeaderF t1 then 57 else 52) + 5, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  · obtain ⟨rfl, rfl⟩ := fixed_shared_byte_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    refine ⟨by omega, Or.inr ?_⟩
    have hpo : g.po w2 w1 := ⟨⟨thread t1, 45, 0, 0⟩, ⟨thread t1, 91, 0, 0⟩,
      by simp [g, ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint],
      by simp [g, ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint],
      ⟨rfl, Or.inl (by decide : 45 < 91)⟩⟩
    let off := if t1.val < 32 then 0 else 4
    have hoff : off < 8 := by dsimp [off]; split_ifs <;> decide
    have hoff4 : off + 4 ≤ 8 := by dsimp [off]; split_ifs <;> decide
    let acc2 := fixedSharedAccess off hoff (fStage5 a0 (tidWarp t1) (tidLane t1))
    let acc1 := fixedSharedAccess off hoff (fStage5 a1 (tidWarp t1) (tidLane t1))
    have hax2 : g.accessesAddress w2 (acc2.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      fixed_mk_accessesAddress w2 _ ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc2⟩
        he2 (by simp [fMemStoreEvent, Event.memory?, acc2, off]) acc2 (Or.inr rfl) i1 _
        (fixed_shared_layoutAt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) w2 off hoff4 _ i1)
    have hax1 : g.accessesAddress w1 (acc1.footprint.byteAt i1) ⟨5, off + i1.val⟩ :=
      fixed_mk_accessesAddress w1 _ ⟨.gpuThread (thread t1), .store, ⟨.weak, none, .generic⟩, none, some acc1⟩
        he1 (by simp [fMemStoreEvent, Event.memory?, acc1, off]) acc1 (Or.inr rfl) i1 _
        (fixed_shared_layoutAt (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) w1 off hoff4 _ i1)
    have heqaddr : acc2.footprint.byteAt i1 = acc1.footprint.byteAt i1 := by
      simp [acc1, acc2, fixedSharedAccess, Footprint.byteAt]
    rw [← heqaddr] at hax1
    rw [hb1]
    exact fixed_mk_sameAddress_cause w2 w1 _ _ hax2 hax1
      ⟨_, by simp [ExecutionGraph.memory?, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.memory?]; rfl, rfl⟩
      ⟨_, by simp [ExecutionGraph.memory?, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.memory?]; rfl, rfl⟩ hpo
  · obtain ⟨rfl, rfl⟩ := fixed_shared_byte_unique t1 t2 i1 i2 hl1 hl2 (hb1.symm.trans hb2)
    exact False.elim (hne (fixed_programPoints p initial a0 a1 hpre profile w1 w2 ⟨thread t1, 91, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])))
  · have hbeq := hb1.symm.trans hb2
    simp only [PhysicalByte.mk.injEq, true_and] at hbeq
    have hi1 := i1.isLt; have hi2 := i2.isLt
    have ht : t1 = t2 := Fin.ext (by omega)
    subst t2
    exact False.elim (hne (fixed_programPoints p initial a0 a1 hpre profile w1 w2
      ⟨thread t1, (if isWarpLeaderF t1 then 103 else 93) + 4, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w1 = some _ from he1, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, show (fixedGraph p initial a0 a1 hpre profile).event? w2 = some _ from he2, fMemStoreEvent, Event.programPoint, EventOrigin.programPoint])))

def fReadSpec (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (base : ExecutionGraph SymbolicByte) (r : Nat) (byte : PhysicalByte) (v : SymbolicByte) : Prop :=
  (∃ (t : Tid) (slot : Fin 4) (i : Fin 8),
    byte = ⟨4, 8 * slot.val + i.val⟩ ∧ v = integerBytes 8 (parameterPointer p slot.val) i ∧
    fIdRank base r = 100 + (slot.val + 1)) ∨
  (∃ (t : Tid) (i : Fin 4),
    byte = ⟨0, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 (a0 t) i ∧
    fIdRank base r = 110) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b0 := if isWarpLeaderF t then 49 else 44
    byte = ⟨5, 4 + i.val⟩ ∧ v = realBytes .f32 (fStage5 a0 ⟨1, by decide⟩ ⟨0, by decide⟩) i ∧
    fIdRank base r = 500 + (b0 + 1)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b0 := if isWarpLeaderF t then 49 else 44
    byte = ⟨5, i.val⟩ ∧ v = realBytes .f32 (fStage5 a0 ⟨0, by decide⟩ ⟨0, by decide⟩) i ∧
    fIdRank base r = 500 + (b0 + 2)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b1 := if isWarpLeaderF t then 57 else 52
    byte = ⟨1, 4 * t.val + i.val⟩ ∧ v = realBytes .f32 (a1 t) i ∧
    fIdRank base r = 900 + (b1 + 8)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b2 := if isWarpLeaderF t then 93 else 83
    byte = ⟨5, 4 + i.val⟩ ∧ v = realBytes .f32 (fStage5 a1 ⟨1, by decide⟩ ⟨0, by decide⟩) i ∧
    fIdRank base r = 1300 + (b2 + 1)) ∨
  (∃ (t : Tid) (i : Fin 4),
    let b2 := if isWarpLeaderF t then 93 else 83
    byte = ⟨5, i.val⟩ ∧ v = realBytes .f32 (fStage5 a1 ⟨0, by decide⟩ ⟨0, by decide⟩) i ∧
    fIdRank base r = 1300 + (b2 + 2)) ∨
  (∃ site : GlobalObservationSite, site ∈ observationSites p ∧
    byte = site.physical ∧ v = fixedObservedMem initial a0 a1 site.physical ∧
    fIdRank base r = 2100)

theorem fixed_reads_cases {r : Nat} {byte : PhysicalByte} {v : SymbolicByte}
    (hr : (fixedGraph p initial a0 a1 hpre profile).toByteGraph.reads r byte v) :
    fReadSpec p initial a0 a1 (fixedBaseGraph p initial a0 a1 hpre profile) r byte v := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  cases he : (fixedGraph p initial a0 a1 hpre profile).event? r with
  | none => simp [he] at hop
  | some ev =>
    simp only [he, Option.bind_some] at hop
    have hmem := (fixedObserved_events_mem ev).mp (List.mem_of_getElem? he)
    rcases hmem with rfl | ⟨t, ht⟩ | rfl | hobs
    · simp [Event.memory?] at hop
    · simp only [fixedThreadEventList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with (((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hst0) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | hst1) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl))
      all_goals
        try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst0 <;> subst hst0)
        try (by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hst1 <;> subst hst1)
        first
        | (simp [Event.memory?, fStartEvent, fShflBflyEvent, fShflIdxEvent,
            fBarArriveEvent, fBarReturnEvent, fExitEvent] at hop; done)
        | (simp [Event.memory?, fMemStoreEvent] at hop; rw [← hop] at hacc; cases hacc; done)
        | skip
      · -- param 0
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedParamAccess p 0).atPhysical (memory p).layout byte v at hat
        rw [fixed_param_atPhysical_iff p] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 0, i, rfl, rfl, by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩
      · -- param 1
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedParamAccess p 1).atPhysical (memory p).layout byte v at hat
        rw [fixed_param_atPhysical_iff p] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 1, i, rfl, rfl, by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩
      · -- param 2
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedParamAccess p 2).atPhysical (memory p).layout byte v at hat
        rw [fixed_param_atPhysical_iff p] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 2, i, rfl, rfl, by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩
      · -- param 3
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedParamAccess p 3).atPhysical (memory p).layout byte v at hat
        rw [fixed_param_atPhysical_iff p] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inl ⟨t, 3, i, rfl, rfl, by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩
      · -- in0
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedGlobalAccess p .in0 t (hpre.noWrap .in0) (a0 t)).atPhysical (memory p).layout byte v at hat
        rw [fixed_global_atPhysical_iff p hpre.noWrap hpre.disjoint] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inl ⟨t, i, rfl, rfl, by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩)
      · -- R0 shared[4]
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedSharedAccess 4 (by decide) _).atPhysical (memory p).layout byte v at hat
        rw [fixed_shared_atPhysical_iff p _ (by decide)] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨t, i, rfl, by simp [fixedForwardData], by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩))
      · -- R0 shared[0]
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedSharedAccess 0 (by decide) _).atPhysical (memory p).layout byte v at hat
        rw [fixed_shared_atPhysical_iff p _ (by decide)] at hat
        simp only [Nat.zero_add] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, rfl, by simp [fixedForwardData], by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩)))
      · -- in1
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedGlobalAccess p .in1 t (hpre.noWrap .in1) (a1 t)).atPhysical (memory p).layout byte v at hat
        rw [fixed_global_atPhysical_iff p hpre.noWrap hpre.disjoint] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, rfl, rfl, by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩))))
      · -- R1 shared[4]
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedSharedAccess 4 (by decide) _).atPhysical (memory p).layout byte v at hat
        rw [fixed_shared_atPhysical_iff p _ (by decide)] at hat; rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, rfl, by simp [fixedForwardData], by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩)))))
      · -- R1 shared[0]
        simp only [Event.memory?, fMemLoadEvent, Option.some.injEq] at hop
        rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
        change (fixedSharedAccess 0 (by decide) _).atPhysical (memory p).layout byte v at hat
        rw [fixed_shared_atPhysical_iff p _ (by decide)] at hat
        simp only [Nat.zero_add] at hat
        rcases hat with ⟨i, rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, i, rfl, by simp [fixedForwardData], by
          simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
            fixedEvRank, fMemLoadEvent, fPointLeader_thread]
          by_cases hl' : isWarpLeaderF t = true <;> simp [hl']⟩))))))
    · simp [Event.memory?] at hop
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      rcases hobs with ⟨site, hsite, rfl⟩
      simp only [observerEvent, Event.memory?, Option.some.injEq] at hop
      rw [← hop] at hacc; simp only [Option.some.injEq] at hacc; rw [← hacc] at hat
      rw [access_atPhysical_iff] at hat
      rcases hat with ⟨i, hlay, hv⟩
      have hi : i = ⟨0, by simp [singletonFootprint]⟩ :=
        Fin.ext (by have := i.isLt; simp [singletonFootprint] at this; omega)
      subst hi
      have haddr : (singletonFootprint site.address).byteAt ⟨0, by simp [singletonFootprint]⟩ = site.address := by
        simp [Footprint.byteAt, singletonFootprint, BitVec.ofNat_toNat]
      have hres := (observationDomain p hpre.noWrap hpre.disjoint).resolved site hsite
      have hlay2 : (memory p).layout site.address = some site.physical := hres
      change (memory p).layout _ = some byte at hlay
      rw [haddr, hlay2] at hlay
      have hbeq : site.physical = byte := Option.some.inj hlay
      subst hbeq
      have hveq : v = fixedObservedMem initial a0 a1 site.physical := hv.symm
      subst hveq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨site, hsite, rfl, rfl, by
        simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? r = some _ from he,
          fixedEvRank, observerEvent]⟩))))))

private theorem fixed_writes_of_store {t : Tid} {inst : Nat} {acc : MemoryAccess SymbolicByte} {w : Nat}
    (hw : (fixedGraph p initial a0 a1 hpre profile).event? w = some (fMemStoreEvent t inst acc))
    (byte : PhysicalByte) (v : SymbolicByte)
    (hat : acc.atPhysical (memory p).layout byte v) :
    (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w byte v :=
  ⟨⟨.gpuThread (thread t), .store, ⟨.weak, none, .generic⟩, none, some acc⟩,
    by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw, fMemStoreEvent, Event.memory?],
    acc, rfl, hat⟩

theorem fixed_exists_shared_write0 (t : Tid) (hl : isWarpLeaderF t = true) :
    let wVal := fStage5 a0 (tidWarp t) (tidLane t)
    ∃ w, (fixedGraph p initial a0 a1 hpre profile).event? w =
        some (fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) wVal)) ∧
      (∀ (i : Fin 4), (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w
        ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ (realBytes .f32 wVal i)) ∧
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w = 145 := by
  let wVal := fStage5 a0 (tidWarp t) (tidLane t)
  have hmem : fMemStoreEvent t 45 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) wVal) ∈
      fixedThreadEventList p hpre.noWrap a0 a1 t := by
    simp [fixedThreadEventList, hl, wVal]
  obtain ⟨w, hw⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) t _ hmem
  refine ⟨w, hw, fun i => fixed_writes_of_store hw _ _ ?_, ?_⟩
  · rw [fixed_shared_atPhysical_iff p _ (by split_ifs <;> omega)]
    exact ⟨i, rfl, rfl⟩
  · simp [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from hw,
      fixedEvRank, fMemStoreEvent, fPointLeader_thread, hl]

theorem fixed_exists_shared_write1 (t : Tid) (hl : isWarpLeaderF t = true) :
    let wVal := fStage5 a1 (tidWarp t) (tidLane t)
    ∃ w, (fixedGraph p initial a0 a1 hpre profile).event? w =
        some (fMemStoreEvent t 91 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) wVal)) ∧
      (∀ (i : Fin 4), (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w
        ⟨5, (if t.val < 32 then 0 else 4) + i.val⟩ (realBytes .f32 wVal i)) ∧
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w = 991 := by
  let wVal := fStage5 a1 (tidWarp t) (tidLane t)
  have hmem : fMemStoreEvent t 91 (fixedSharedAccess (if t.val < 32 then 0 else 4) (by split_ifs <;> omega) wVal) ∈
      fixedThreadEventList p hpre.noWrap a0 a1 t := by
    simp [fixedThreadEventList, hl, wVal]
  obtain ⟨w, hw⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) t _ hmem
  refine ⟨w, hw, fun i => fixed_writes_of_store hw _ _ ?_, ?_⟩
  · rw [fixed_shared_atPhysical_iff p _ (by split_ifs <;> omega)]
    exact ⟨i, rfl, rfl⟩
  · simp [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from hw,
      fixedEvRank, fMemStoreEvent, fPointLeader_thread, hl]

theorem fixed_exists_global_out0_write (t : Tid) :
    let b1 := if isWarpLeaderF t then 57 else 52
    ∃ w, (∀ (i : Fin 4), (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w
        ⟨2, 4 * t.val + i.val⟩ (realBytes .f32 (ctaSum a0) i)) ∧
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w = 900 + (b1 + 5) := by
  let b1 := if isWarpLeaderF t then 57 else 52
  have hmem : fMemStoreEvent t (b1 + 5) (fixedGlobalAccess p .out0 t (hpre.noWrap .out0) (ctaSum a0)) ∈
      fixedThreadEventList p hpre.noWrap a0 a1 t := by
    by_cases hl : isWarpLeaderF t = true <;> simp [fixedThreadEventList, fixedForwardData, b1, hl]
  obtain ⟨w, hw⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) t _ hmem
  refine ⟨w, fun i => fixed_writes_of_store hw _ _ ?_, ?_⟩
  · rw [fixed_global_atPhysical_iff p hpre.noWrap hpre.disjoint]
    exact ⟨i, rfl, rfl⟩
  · simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from hw,
      fixedEvRank, fMemStoreEvent, fPointLeader_thread, b1]
    by_cases hl : isWarpLeaderF t = true <;> simp [hl]

theorem fixed_exists_global_out1_write (t : Tid) :
    let b3 := if isWarpLeaderF t then 103 else 93
    ∃ w, (∀ (i : Fin 4), (fixedGraph p initial a0 a1 hpre profile).toByteGraph.writes w
        ⟨3, 4 * t.val + i.val⟩ (realBytes .f32 (ctaSum a1) i)) ∧
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w = 1700 + (b3 + 4) := by
  let b3 := if isWarpLeaderF t then 103 else 93
  have hmem : fMemStoreEvent t (b3 + 4) (fixedGlobalAccess p .out1 t (hpre.noWrap .out1) (ctaSum a1)) ∈
      fixedThreadEventList p hpre.noWrap a0 a1 t := by
    by_cases hl : isWarpLeaderF t = true <;> simp [fixedThreadEventList, fixedForwardData, b3, hl]
  obtain ⟨w, hw⟩ := fnv_event_of_thread_mem (p := p) (initial := initial) (a0 := a0) (a1 := a1) (hpre := hpre) (profile := profile) t _ hmem
  refine ⟨w, fun i => fixed_writes_of_store hw _ _ ?_, ?_⟩
  · rw [fixed_global_atPhysical_iff p hpre.noWrap hpre.disjoint]
    exact ⟨i, rfl, rfl⟩
  · simp only [fIdRank, show (fixedBaseGraph p initial a0 a1 hpre profile).event? w = some _ from hw,
      fixedEvRank, fMemStoreEvent, fPointLeader_thread, b3]
    by_cases hl : isWarpLeaderF t = true <;> simp [hl]

theorem fixed_rfEndpoints :
    (fixedGraph p initial a0 a1 hpre profile).rfEndpoints := by
  intro byte s r hrf
  refine ⟨hrf.1, hrf.2.1⟩

theorem fixed_coEndpoints :
    (fixedGraph p initial a0 a1 hpre profile).coEndpoints := by
  intro byte s1 s2 hco
  rcases hco with ⟨v1, v2, hs1, hs2, _⟩
  exact ⟨⟨v1, hs1⟩, ⟨v2, hs2⟩⟩

private theorem fixed_read_rank_mem {r : Nat} {b : PhysicalByte} {vr : SymbolicByte}
    (hr : fReadSpec p initial a0 a1 (fixedBaseGraph p initial a0 a1 hpre profile) r b vr) :
    let rk := fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) r
    rk = 101 ∨ rk = 102 ∨ rk = 103 ∨ rk = 104 ∨ rk = 110 ∨
    rk = 545 ∨ rk = 546 ∨ rk = 550 ∨ rk = 551 ∨
    rk = 960 ∨ rk = 965 ∨ rk = 1384 ∨ rk = 1385 ∨ rk = 1394 ∨ rk = 1395 ∨ rk = 2100 := by
  rcases hr with
    ⟨_, slot, _, _, _, hrk⟩ | ⟨_, _, _, _, hrk⟩ | ⟨t, _, _, _, hrk⟩ |
    ⟨t, _, _, _, hrk⟩ | ⟨t, _, _, _, hrk⟩ | ⟨t, _, _, _, hrk⟩ |
    ⟨t, _, _, _, hrk⟩ | ⟨_, _, _, _, hrk⟩
  · fin_cases slot <;> simp only at hrk <;> omega
  · omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrk <;> omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrk <;> omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrk <;> omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrk <;> omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrk <;> omega
  · omega

private theorem fixed_write_rank_mem {w : Nat} {b : PhysicalByte} {vw : SymbolicByte}
    (hw : fWriteSpec p hpre.noWrap a0 a1 (fixedBaseGraph p initial a0 a1 hpre profile) w b vw) :
    let rk := fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w
    rk = 145 ∨ rk = 957 ∨ rk = 962 ∨ rk = 991 ∨ rk = 1797 ∨ rk = 1807 := by
  rcases hw with
    ⟨_, _, _, _, _, _, hrkw⟩ | ⟨t, _, _, _, _, hrkw⟩ |
    ⟨_, _, _, _, _, _, hrkw⟩ | ⟨t, _, _, _, _, hrkw⟩
  · omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrkw <;> omega
  · omega
  · by_cases hl : isWarpLeaderF t = true <;> simp [hl] at hrkw <;> omega

theorem fixed_read_write_rank_ne {r w : Nat} {br bw : PhysicalByte} {vr vw : SymbolicByte}
    (hr : fReadSpec p initial a0 a1 (fixedBaseGraph p initial a0 a1 hpre profile) r br vr)
    (hw : fWriteSpec p hpre.noWrap a0 a1 (fixedBaseGraph p initial a0 a1 hpre profile) w bw vw) :
    fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) w ≠
      fIdRank (fixedBaseGraph p initial a0 a1 hpre profile) r := by
  have h1 := fixed_read_rank_mem hr
  have h2 := fixed_write_rank_mem hw
  rcases h2 with h | h | h | h | h | h <;> rw [h] <;>
    rcases h1 with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
    omega


end WitnessMemory

end Cutlass.Bug0007CtaReduce
