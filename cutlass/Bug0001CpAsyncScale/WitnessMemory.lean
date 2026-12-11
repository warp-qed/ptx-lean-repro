import cutlass.Bug0001CpAsyncScale.WitnessOrder

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

theorem WitnessSetup.writes_cases (S : WitnessSetup) (id : Nat) (byte : PhysicalByte)
    (v : SymbolicByte) (hw : S.g.toByteGraph.writes id byte v) :
    (∃ (t : Tid) (i : Fin 4), id = wStSmemId S.isBuggy t ∧ byte = ⟨3, 4 * t.val + i.val⟩ ∧
      v = integerBytes 4 (S.prevSmem t) i) ∨
    (∃ (t : Tid) (_ : hasCp S.isBuggy t = true) (i : Fin 4), id = wCpStoreId S.isBuggy t ∧
      byte = ⟨3, 4 * t.val + i.val⟩ ∧ v = integerBytes 4 (S.s0 t) i) ∨
    (∃ (t : Tid) (i : Fin 4), id = wStOutId S.isBuggy t ∧ byte = ⟨2, 4 * (peerTid t).val + i.val⟩ ∧
      v = integerBytes 4 (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t)) i) := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at hop; dsimp only [Option.bind_some] at hop
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at hop; simp [Event.memory?] at hop
    | kEnd => rw [hd] at hop; simp [Event.memory?] at hop
    | tEv t k =>
      rw [hd] at hop
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at hop
      unfold WitnessSetup.threadEv at hop
      split_ifs at hop with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent, Event.memory?] at hop
        all_goals subst op; simp at hacc
        all_goals subst acc; try simp only [sharedAccessU32, globalAccessU32] at hat
        · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff S.p t _ byte v).mp hat
          exact Or.inl ⟨t, i, rfl, hb, hv⟩
        · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff S.p t _ byte v).mp hat
          exact Or.inr (Or.inl ⟨t, hcp, i, rfl, hb, hv⟩)
        · obtain ⟨i, hb, hv⟩ := (globalBytes4_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .out (peerTid t) _ byte v).mp hat
          exact Or.inr (Or.inr ⟨t, i, by simp [wStOutId, hcp], hb, hv⟩)
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent, Event.memory?] at hop
        all_goals subst op; simp at hacc
        all_goals subst acc; try simp only [sharedAccessU32, globalAccessU32] at hat
        · obtain ⟨i, hb, hv⟩ := (sharedBytes4_atPhysical_iff S.p t _ byte v).mp hat
          exact Or.inl ⟨t, i, rfl, hb, hv⟩
        · obtain ⟨i, hb, hv⟩ := (globalBytes4_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .out (peerTid t) _ byte v).mp hat
          exact Or.inr (Or.inr ⟨t, i, by simp [wStOutId, hcp], hb, hv⟩)
  · cases he : S.g.event? id with
    | none => simp [he] at hop
    | some ev =>
      obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
      rw [he] at hop; simp [observerEvent, Event.memory?] at hop; subst op; simp at hacc

theorem WitnessSetup.reads_cases (S : WitnessSetup) (id : Nat) (byte : PhysicalByte)
    (v : SymbolicByte) (hr : S.g.toByteGraph.reads id byte v) :
    (byte.allocation = 4 ∧ v = S.initial byte) ∨
    (byte.allocation = 1 ∧ v = S.initial byte) ∨
    (byte.allocation = 0 ∧ v = S.initial byte) ∨
    (∃ (t : Tid) (i : Fin 4), id = wLdSmemId S.isBuggy (peerTid t) ∧
      byte = ⟨3, 4 * t.val + i.val⟩ ∧ v = integerBytes 4 (finalSmemVal S.isBuggy S.s0 S.prevSmem t) i) ∨
    (wPfxLen S.isBuggy ≤ id ∧
      ((byte.allocation = 0 ∨ byte.allocation = 1) ∧ v = S.initial byte ∨
       ∃ (t : Tid) (i : Fin 4), byte = ⟨2, 4 * (peerTid t).val + i.val⟩ ∧
         v = integerBytes 4 (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t)) i)) := by
  obtain ⟨op, hop, acc, hacc, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hop
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at hop; dsimp only [Option.bind_some] at hop
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at hop; simp [Event.memory?] at hop
    | kEnd => rw [hd] at hop; simp [Event.memory?] at hop
    | tEv t k =>
      rw [hd] at hop
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at hop
      unfold WitnessSetup.threadEv at hop
      split_ifs at hop with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent, Event.memory?] at hop
        all_goals subst op; simp at hacc
        all_goals subst acc; try simp only [sharedAccessU32, globalAccessU32] at hat
        · obtain ⟨i, rfl, rfl⟩ := (param64_atPhysical_iff S.p 0 (by decide) _ byte v).mp hat
          have hi := i.isLt
          refine Or.inl ⟨rfl, ?_⟩
          rw [S.pre.parameterBytes ⟨0 + i.val, by omega⟩]; simp [parameterByte, hi]
        · obtain ⟨i, rfl, rfl⟩ := (param64_atPhysical_iff S.p 8 (by decide) _ byte v).mp hat
          have hi := i.isLt
          refine Or.inl ⟨rfl, ?_⟩
          rw [S.pre.parameterBytes ⟨8 + i.val, by omega⟩]; simp [parameterByte]; omega
        · obtain ⟨i, rfl, rfl⟩ := (param64_atPhysical_iff S.p 16 (by decide) _ byte v).mp hat
          have hi := i.isLt
          refine Or.inl ⟨rfl, ?_⟩
          rw [S.pre.parameterBytes ⟨16 + i.val, by omega⟩]; simp [parameterByte]; omega
        · obtain ⟨i, rfl, rfl⟩ := (globalBytes4_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .prevSmem t _ byte v).mp hat
          exact Or.inr (Or.inl ⟨rfl, (S.pre.prevSmemBytes t i).symm⟩)
        · obtain ⟨i, rfl, rfl⟩ := (globalBytes4_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .stage0 t _ byte v).mp hat
          exact Or.inr (Or.inr (Or.inl ⟨rfl, (S.pre.stage0Bytes t i).symm⟩))
        · obtain ⟨i, rfl, rfl⟩ := (sharedBytes4_atPhysical_iff S.p (peerTid t) _ byte v).mp hat
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨peerTid t, i, ?_, rfl, rfl⟩)))
          rw [peerTid_involutive]; simp [wLdSmemId, hcp]
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent, Event.memory?] at hop
        all_goals subst op; simp at hacc
        all_goals subst acc; try simp only [sharedAccessU32, globalAccessU32] at hat
        · obtain ⟨i, rfl, rfl⟩ := (param64_atPhysical_iff S.p 0 (by decide) _ byte v).mp hat
          have hi := i.isLt
          refine Or.inl ⟨rfl, ?_⟩
          rw [S.pre.parameterBytes ⟨0 + i.val, by omega⟩]; simp [parameterByte, hi]
        · obtain ⟨i, rfl, rfl⟩ := (param64_atPhysical_iff S.p 8 (by decide) _ byte v).mp hat
          have hi := i.isLt
          refine Or.inl ⟨rfl, ?_⟩
          rw [S.pre.parameterBytes ⟨8 + i.val, by omega⟩]; simp [parameterByte]; omega
        · obtain ⟨i, rfl, rfl⟩ := (param64_atPhysical_iff S.p 16 (by decide) _ byte v).mp hat
          have hi := i.isLt
          refine Or.inl ⟨rfl, ?_⟩
          rw [S.pre.parameterBytes ⟨16 + i.val, by omega⟩]; simp [parameterByte]; omega
        · obtain ⟨i, rfl, rfl⟩ := (globalBytes4_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .prevSmem t _ byte v).mp hat
          exact Or.inr (Or.inl ⟨rfl, (S.pre.prevSmemBytes t i).symm⟩)
        · obtain ⟨i, rfl, rfl⟩ := (sharedBytes4_atPhysical_iff S.p (peerTid t) _ byte v).mp hat
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨peerTid t, i, ?_, rfl, rfl⟩)))
          rw [peerTid_involutive]; simp [wLdSmemId, hcp]
  · have hge : wPfxLen S.isBuggy ≤ id := Nat.le_of_not_lt hlt
    cases he : S.g.event? id with
    | none => simp [he] at hop
    | some ev =>
      obtain ⟨site, hs, rfl⟩ := S.event?_obs hge he
      rw [he] at hop; simp [observerEvent, Event.memory?] at hop; subst op; simp at hacc; subst acc
      have hres := S.obs.domain.resolved site hs
      dsimp only [WitnessSetup.obs, WitnessSetup.kernel] at hres
      rw [access_atPhysical_iff] at hat
      obtain ⟨k, hlay, hv⟩ := hat
      have hk0 : k.val = 0 := by have hk := k.isLt; simp [singletonFootprint] at hk; omega
      have hba : (singletonFootprint site.address).byteAt k = site.address := by
        rcases site.address with ⟨sp, off⟩; simp [singletonFootprint, Footprint.byteAt, hk0]
      rw [hba] at hlay
      change (memory S.p).layout site.address = some byte at hlay
      rw [hres] at hlay; injection hlay with hpb; subst hpb
      have hveq : v = S.obsMem site.physical := hv.symm
      subst hveq
      dsimp only [WitnessSetup.obs, observationDomain, observationSites, bufferSites] at hs
      simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hs
      rcases hs with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hge, Or.inl ⟨Or.inl rfl, by simp [WitnessSetup.obsMem, witnessObsMem, Buffer.alloc]⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hge, Or.inl ⟨Or.inr rfl, by simp [WitnessSetup.obsMem, witnessObsMem, Buffer.alloc]⟩⟩)))
      · have hi := i.isLt
        let u : Tid := peerTid ⟨i.val / 4, by omega⟩
        let j : Fin 4 := ⟨i.val % 4, by omega⟩
        have hpu : peerTid u = ⟨i.val / 4, by omega⟩ := peerTid_involutive _
        refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hge, Or.inr ⟨u, j, ?_, ?_⟩⟩)))
        · simp [Buffer.alloc, hpu, j]; omega
        · simp [WitnessSetup.obsMem, witnessObsMem, Buffer.alloc, hi, hpu, j]

theorem WitnessSetup.writes_stSmem (S : WitnessSetup) (t : Tid) (i : Fin 4) :
    S.g.toByteGraph.writes (wStSmemId S.isBuggy t) ⟨3, 4 * t.val + i.val⟩ (integerBytes 4 (S.prevSmem t) i) := by
  have hev : S.g.event? (wStSmemId S.isBuggy t) = some (storeSharedEvent t t 13 (S.prevSmem t)) := by
    have hlt : wStSmemId S.isBuggy t < wPfxLen S.isBuggy := by cases S.isBuggy <;> fin_cases t <;> decide
    rw [S.event?_lt hlt]
    cases hb : S.isBuggy <;> fin_cases t <;>
      simp [wStSmemId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
        WitnessSetup.threadEvCp, WitnessSetup.threadEvNoCp, hasCp, hb]
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hev, storeSharedEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (sharedAccessU32 t (S.prevSmem t)).atPhysical (memory S.p).layout _ _
  rw [sharedAccessU32, sharedBytes4_atPhysical_iff]; exact ⟨i, rfl, rfl⟩

theorem WitnessSetup.writes_cpStore (S : WitnessSetup) (t : Tid) (hcp : hasCp S.isBuggy t = true) (i : Fin 4) :
    S.g.toByteGraph.writes (wCpStoreId S.isBuggy t) ⟨3, 4 * t.val + i.val⟩ (integerBytes 4 (S.s0 t) i) := by
  have hev : S.g.event? (wCpStoreId S.isBuggy t) =
      some (cpAsyncStoreEvent t t (if S.isBuggy then 15 else 21) (integerBytes 4 (S.s0 t))) := by
    have hlt : wCpStoreId S.isBuggy t < wPfxLen S.isBuggy := by
      cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;> decide
    rw [S.event?_lt hlt]
    cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;>
      simp [wCpStoreId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
        WitnessSetup.threadEvCp, hasCp, hb]
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hev, cpAsyncStoreEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (sharedAccessBytes4 t (integerBytes 4 (S.s0 t))).atPhysical (memory S.p).layout _ _
  rw [sharedBytes4_atPhysical_iff]; exact ⟨i, rfl, rfl⟩

theorem WitnessSetup.writes_latestSmem (S : WitnessSetup) (t : Tid) (i : Fin 4) :
    S.g.toByteGraph.writes (wLatestSmemId S.isBuggy t) ⟨3, 4 * t.val + i.val⟩
      (integerBytes 4 (finalSmemVal S.isBuggy S.s0 S.prevSmem t) i) := by
  unfold wLatestSmemId finalSmemVal
  cases hcp : hasCp S.isBuggy t
  · simpa [hcp] using S.writes_stSmem t i
  · simpa [hcp] using S.writes_cpStore t hcp i

theorem WitnessSetup.writes_stOut (S : WitnessSetup) (t : Tid) (i : Fin 4) :
    S.g.toByteGraph.writes (wStOutId S.isBuggy t) ⟨2, 4 * (peerTid t).val + i.val⟩
      (integerBytes 4 (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t)) i) := by
  have hev : S.g.event? (wStOutId S.isBuggy t) =
      some (storeGlobalEvent S.p t .out (peerTid t) (S.pre.noWrap .out)
        (if hasCp S.isBuggy t then (if S.isBuggy then 24 else 34) else 26)
        (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t))) := by
    have hlt : wStOutId S.isBuggy t < wPfxLen S.isBuggy := by cases S.isBuggy <;> fin_cases t <;> decide
    rw [S.event?_lt hlt]
    cases hb : S.isBuggy <;> fin_cases t <;>
      simp [wStOutId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
        WitnessSetup.threadEvCp, WitnessSetup.threadEvNoCp, hasCp, hb]
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hev, storeGlobalEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (globalAccessU32 S.p .out (peerTid t) (S.pre.noWrap .out) _).atPhysical (memory S.p).layout _ _
  rw [globalAccessU32, globalBytes4_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint]; exact ⟨i, rfl, rfl⟩

theorem WitnessSetup.rf_rank (S : WitnessSetup) (byte : PhysicalByte) (w r : Nat)
    (h : S.g.rf byte (.event w) r) : evRank S.isBuggy w < evRank S.isBuggy r := by
  obtain ⟨⟨v, hr⟩, hcases⟩ := h
  rcases hcases with ⟨_, hno⟩ | ⟨t, ha, hlo, hhi, heq⟩ | ⟨t, ha, hlo, hhi, heq⟩
  · cases hno
  · injection heq with hw; subst hw
    rcases S.reads_cases r byte v hr with ⟨h4, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨u, i, rfl, hb, _⟩ | ⟨_, ⟨h01, _⟩ | ⟨_, _, hb, _⟩⟩
    · omega
    · omega
    · omega
    · have hoff : byte.offset = 4 * u.val + i.val := congrArg PhysicalByte.offset hb
      have htu : t = u := Fin.ext (by have := i.isLt; omega)
      subst htu
      have hr1 : evRank S.isBuggy (wLatestSmemId S.isBuggy t) ≤ 18 := by
        cases hb' : S.isBuggy <;> fin_cases t <;> decide
      have hr2 : evRank S.isBuggy (wLdSmemId S.isBuggy (peerTid t)) = 31 := by
        cases hb' : S.isBuggy <;> fin_cases t <;> decide
      omega
    · omega
    · simp [hb] at ha
  · injection heq with hw; subst hw
    rcases S.reads_cases r byte v hr with ⟨h4, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩ | ⟨_, _, _, hb, _⟩ | ⟨hge, _⟩
    · omega
    · omega
    · omega
    · simp [hb] at ha
    · have hr1 : evRank S.isBuggy (wStOutId S.isBuggy t) = 32 := by
        cases hb' : S.isBuggy <;> fin_cases t <;> decide
      have hr2 : 50 ≤ evRank S.isBuggy r := by simp [evRank, Nat.not_lt.mpr hge]
      omega

theorem WitnessSetup.co_rank (S : WitnessSetup) (byte : PhysicalByte) (a b : Nat)
    (h : S.g.co byte (.event a) (.event b)) : evRank S.isBuggy a < evRank S.isBuggy b := by
  rcases h with ⟨_, _, _, hno, _⟩ | ⟨t, hcp, _, _, _, ha, hb⟩
  · cases hno
  · injection ha with ha; injection hb with hb; subst ha; subst hb
    cases hbug : S.isBuggy <;> fin_cases t <;> simp [hasCp, hbug] at hcp <;> decide

theorem WitnessSetup.fr_empty (S : WitnessSetup) (byte : PhysicalByte) (r w : Nat) :
    ¬ S.g.toByteGraph.fr byte r w := by
  rintro ⟨src, hrf, hco⟩
  obtain ⟨⟨vr, hread⟩, hrc⟩ := hrf
  rcases hrc with ⟨ha, rfl⟩ | ⟨t, ha, hlo, hhi, rfl⟩ | ⟨t, ha, hlo, hhi, rfl⟩
  · rcases hco with ⟨w', vw, _, _, hww⟩ | ⟨_, _, ha3, _, _, hno, _⟩
    · rcases S.writes_cases w' byte vw hww with ⟨_, _, _, hb, _⟩ | ⟨_, _, _, _, hb, _⟩ | ⟨_, _, _, hb, _⟩ <;>
        simp [hb] at ha
    · cases hno
  · rcases hco with ⟨_, _, _, hno, _⟩ | ⟨u, hcp, _, hlo', hhi', heq, _⟩
    · cases hno
    · injection heq with heq
      have htu : t = u := Fin.ext (by omega)
      subst htu
      simp [wLatestSmemId, hcp] at heq
      cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;>
        simp [wCpStoreId, wStSmemId, wThreadBase, hb] at heq
  · rcases hco with ⟨_, _, _, hno, _⟩ | ⟨_, _, ha3, _⟩
    · cases hno
    · omega

theorem WitnessSetup.cause_rank (S : WitnessSetup) (byte : PhysicalByte) (x y : Nat)
    (h : S.witness.cause (.single S.obs) byte x y) :
    evRank S.isBuggy x < evRank S.isBuggy y :=
  CpBarEvents.cause_rank_lt S.g S.cpBarEvents S.witness.barriers S.witness.mbarriers
    (evRank S.isBuggy) S.noRelease (fun _ _ h => h) S.po_rank S.barSW_rank S.compSW_rank
    S.asyncIssueOrder_rank S.copyReadWriteOrder_rank S.groupCompletionOrder_rank S.rf_rank byte x y h

theorem WitnessSetup.cause_stSmem_to_cpStore (S : WitnessSetup) (t : Tid)
    (hcp : hasCp S.isBuggy t = true) (i : Fin 4) :
    S.witness.cause (.single S.obs) ⟨3, 4 * t.val + i.val⟩ (wStSmemId S.isBuggy t) (wCpStoreId S.isBuggy t) := by
  let addr : ByteAddress := (sharedAccessU32 t (S.prevSmem t)).footprint.byteAt i
  have hst : S.g.event? (wStSmemId S.isBuggy t) = some (storeSharedEvent t t 13 (S.prevSmem t)) := by
    have hlt : wStSmemId S.isBuggy t < wPfxLen S.isBuggy := by cases S.isBuggy <;> fin_cases t <;> decide
    rw [S.event?_lt hlt]
    cases hb : S.isBuggy <;> fin_cases t <;>
      simp [wStSmemId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
        WitnessSetup.threadEvCp, WitnessSetup.threadEvNoCp, hasCp, hb]
  have hcs : S.g.event? (wCpStoreId S.isBuggy t) =
      some (cpAsyncStoreEvent t t (if S.isBuggy then 15 else 21) (integerBytes 4 (S.s0 t))) := by
    have hlt : wCpStoreId S.isBuggy t < wPfxLen S.isBuggy := by
      cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;> decide
    rw [S.event?_lt hlt]
    cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;>
      simp [wCpStoreId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
        WitnessSetup.threadEvCp, hasCp, hb]
  have his : S.g.asyncIssue? (wCpIssueId S.isBuggy t) =
      some (⟨thread t, if S.isBuggy then 15 else 21, 0, 0⟩,
        ⟨⟨thread t, if S.isBuggy then 15 else 21, 0⟩, .group .copy⟩) := by
    simp [ExecutionGraph.asyncIssue?, S.ev_cpIssue t hcp, cpAsyncIssueEvent]
  have heff : S.g.asyncEffectOf (wCpIssueId S.isBuggy t) (wCpStoreId S.isBuggy t) :=
    ⟨_, _, _, his, hcs, rfl⟩
  have hcio : S.g.copyIssueOrder (wCpIssueId S.isBuggy t) (wCpStoreId S.isBuggy t) :=
    ⟨⟨heff, by simp [ExecutionGraph.memory?, hcs, cpAsyncStoreEvent, Event.memory?],
      _, _, his, by intro h; cases h⟩, _, _, his, rfl⟩
  have hpo : S.g.po (wStSmemId S.isBuggy t) (wCpIssueId S.isBuggy t) := by
    refine ⟨⟨thread t, 13, 0, 0⟩, ⟨thread t, if S.isBuggy then 15 else 21, 0, 0⟩, ?_, ?_,
      rfl, Or.inl (by cases S.isBuggy <;> simp)⟩
    · simp [ExecutionGraph.programPoint, hst, storeSharedEvent, Event.programPoint, EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint, S.ev_cpIssue t hcp, cpAsyncIssueEvent, Event.programPoint, EventOrigin.programPoint]
  have hlay : (memory S.p).layout addr = some ⟨3, 4 * t.val + i.val⟩ :=
    sharedBytes4_byte_resolves S.p t (integerBytes 4 (S.prevSmem t)) i
  have hacc1 : S.g.accessesAddress (wStSmemId S.isBuggy t) addr ⟨3, 4 * t.val + i.val⟩ :=
    ⟨hlay, _, sharedAccessU32 t (S.prevSmem t),
      by simp [ExecutionGraph.memory?, hst, storeSharedEvent, Event.memory?]; rfl,
      Or.inr rfl, Footprint.at_mem (sharedAccessU32 t (S.prevSmem t)).footprint i⟩
  have hacc2 : S.g.accessesAddress (wCpStoreId S.isBuggy t) addr ⟨3, 4 * t.val + i.val⟩ :=
    ⟨hlay, _, sharedAccessBytes4 t (integerBytes 4 (S.s0 t)),
      by simp [ExecutionGraph.memory?, hcs, cpAsyncStoreEvent, Event.memory?]; rfl,
      Or.inr rfl, Footprint.at_mem (sharedAccessBytes4 t (integerBytes 4 (S.s0 t))).footprint i⟩
  have hp1 : S.g.memoryProxy (wStSmemId S.isBuggy t) .generic :=
    ⟨_, by simp [ExecutionGraph.memory?, hst, storeSharedEvent, Event.memory?]; rfl, rfl⟩
  have hp2 : S.g.memoryProxy (wCpStoreId S.isBuggy t) .generic :=
    ⟨_, by simp [ExecutionGraph.memory?, hcs, cpAsyncStoreEvent, Event.memory?]; rfl, rfl⟩
  have hbase := Rel.tc_trans (S.g.po_into_copy_base S.witness.barriers hpo)
    (S.g.copy_order_into_copy_base S.witness.barriers (Or.inl hcio))
  have hcc := S.g.generic_cause_for_base (S.g.copyBaseCausality S.witness.barriers)
    ⟨3, 4 * t.val + i.val⟩ (wStSmemId S.isBuggy t) (wCpStoreId S.isBuggy t) addr hacc1 hacc2 hp1 hp2 hbase
  exact S.g.copy_aware_cause_subset_wgmma_cause S.witness.barriers S.witness.mbarriers _
    (S.g.copy_cause_subset_copy_aware_cause S.witness.barriers S.witness.mbarriers _ hcc)

end Cutlass.Bug0001CpAsyncScale
