import cutlass.Bug0001CpAsyncScale.WitnessSetup

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

def WitnessSetup.threadPPCp (S : WitnessSetup) (t : Tid) : Nat → Option ProgramPoint
  | 0 => some ⟨thread t, 0, 0, 0⟩
  | 1 => some ⟨thread t, 1, 0, 0⟩
  | 2 => some ⟨thread t, 2, 0, 0⟩
  | 3 => some ⟨thread t, 3, 0, 0⟩
  | 4 => some ⟨thread t, 9, 0, 0⟩
  | 5 => some ⟨thread t, 13, 0, 0⟩
  | 6 => some ⟨thread t, if S.isBuggy then 15 else 21, 0, 0⟩
  | 7 => none
  | 8 => none
  | 9 => some ⟨thread t, (if S.isBuggy then 15 else 21) + 1, 0, 0⟩
  | 10 => some ⟨thread t, (if S.isBuggy then 15 else 21) + 2, 0, 0⟩
  | 11 => some ⟨thread t, if S.isBuggy then 18 else 25, 0, 0⟩
  | 12 => some ⟨thread t, if S.isBuggy then 18 else 25, 1, 1⟩
  | 13 => some ⟨thread t, if S.isBuggy then 21 else 29, 0, 0⟩
  | 14 => some ⟨thread t, if S.isBuggy then 24 else 34, 0, 0⟩
  | _ => some ⟨thread t, if S.isBuggy then 25 else 35, 0, 0⟩

def WitnessSetup.threadPPNoCp (t : Tid) : Nat → Option ProgramPoint
  | 0 => some ⟨thread t, 0, 0, 0⟩
  | 1 => some ⟨thread t, 1, 0, 0⟩
  | 2 => some ⟨thread t, 2, 0, 0⟩
  | 3 => some ⟨thread t, 3, 0, 0⟩
  | 4 => some ⟨thread t, 9, 0, 0⟩
  | 5 => some ⟨thread t, 13, 0, 0⟩
  | 6 => some ⟨thread t, 17, 0, 0⟩
  | 7 => some ⟨thread t, 17, 1, 1⟩
  | 8 => some ⟨thread t, 21, 0, 0⟩
  | 9 => some ⟨thread t, 26, 0, 0⟩
  | _ => some ⟨thread t, 27, 0, 0⟩

def WitnessSetup.threadPP (S : WitnessSetup) (t : Tid) (k : Nat) : Option ProgramPoint :=
  if hasCp S.isBuggy t then S.threadPPCp t k else WitnessSetup.threadPPNoCp t k

theorem WitnessSetup.threadEv_pp (S : WitnessSetup) (t : Tid) (k : Nat) :
    (S.threadEv t k).programPoint = S.threadPP t k := by
  unfold WitnessSetup.threadEv WitnessSetup.threadPP
  split_ifs
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [WitnessSetup.threadEvCp, WitnessSetup.threadPPCp, Event.programPoint,
        EventOrigin.programPoint, startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
        cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent,
        barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent]
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [WitnessSetup.threadEvNoCp, WitnessSetup.threadPPNoCp, Event.programPoint,
        EventOrigin.programPoint, startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent,
        barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent]

theorem WitnessSetup.programPoint_cases (S : WitnessSetup) {id : Nat} {pt : ProgramPoint}
    (h : S.g.programPoint id = some pt) :
    ∃ (t : Tid) (k : Nat), k < wThreadLen S.isBuggy t ∧
      id = wThreadBase S.isBuggy t + k ∧ S.threadPP t k = some pt := by
  unfold ExecutionGraph.programPoint at h
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at h; dsimp only [Option.bind_some] at h
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at h; simp [Event.programPoint, EventOrigin.programPoint] at h
    | kEnd => rw [hd] at h; simp [Event.programPoint, EventOrigin.programPoint] at h
    | tEv t k =>
      rw [hd] at h; rw [S.threadEv_pp] at h
      obtain ⟨hk, hid⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      exact ⟨t, k, hk, hid, h⟩
  · cases he : S.g.event? id with
    | none => simp [he] at h
    | some ev =>
      obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
      rw [he] at h; simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at h

private def ppOrd (pt : ProgramPoint) : Nat :=
  2 * pt.instruction + pt.phase

private def threadPPOrdCp (isBuggy : Bool) : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 18
  | 5 => 26
  | 6 => 2 * (if isBuggy then 15 else 21)
  | 7 => 0
  | 8 => 0
  | 9 => 2 * ((if isBuggy then 15 else 21) + 1)
  | 10 => 2 * ((if isBuggy then 15 else 21) + 2)
  | 11 => 2 * (if isBuggy then 18 else 25)
  | 12 => 2 * (if isBuggy then 18 else 25) + 1
  | 13 => 2 * (if isBuggy then 21 else 29)
  | 14 => 2 * (if isBuggy then 24 else 34)
  | _ => 2 * (if isBuggy then 25 else 35)

private def threadPPOrdNoCp : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 6
  | 4 => 18
  | 5 => 26
  | 6 => 34
  | 7 => 35
  | 8 => 42
  | 9 => 52
  | _ => 54

private theorem threadPP_ppOrd (S : WitnessSetup) (t : Tid) {k : Nat} {pt : ProgramPoint}
    (hk : k < wThreadLen S.isBuggy t) (h : S.threadPP t k = some pt) :
    pt.phase ≤ 1 ∧ pt.slot = pt.phase ∧
    ppOrd pt = (if hasCp S.isBuggy t then threadPPOrdCp S.isBuggy k else threadPPOrdNoCp k) := by
  unfold WitnessSetup.threadPP at h
  unfold wThreadLen at hk
  split_ifs at hk h with hcp
  · simp only [hcp, ↓reduceIte]
    have ⟨f, hf⟩ : ∃ f : Fin 16, f.val = k := ⟨⟨k, hk⟩, rfl⟩
    subst hf
    fin_cases f <;> simp [WitnessSetup.threadPPCp] at h <;> (subst pt; cases S.isBuggy <;> simp [ppOrd, threadPPOrdCp])
  · simp only [hcp, Bool.false_eq_true, ↓reduceIte]
    have ⟨f, hf⟩ : ∃ f : Fin 11, f.val = k := ⟨⟨k, hk⟩, rfl⟩
    subst hf
    fin_cases f <;> simp [WitnessSetup.threadPPNoCp] at h <;> (subst pt; simp [ppOrd, threadPPOrdNoCp])

private theorem threadPP_not_7_8 (S : WitnessSetup) (t : Tid) {k : Nat} {pt : ProgramPoint}
    (hcp : hasCp S.isBuggy t = true) (h : S.threadPP t k = some pt) : k ≠ 7 ∧ k ≠ 8 := by
  constructor <;> (intro hk; subst hk; simp [WitnessSetup.threadPP, WitnessSetup.threadPPCp, hcp] at h)

private theorem threadPPOrdCp_strict (isBuggy : Bool) {k1 k2 : Nat}
    (hk1 : k1 < 16) (hk2 : k2 < 16) (h17 : k1 ≠ 7) (h18 : k1 ≠ 8) (h27 : k2 ≠ 7) (h28 : k2 ≠ 8) :
    (threadPPOrdCp isBuggy k1 = threadPPOrdCp isBuggy k2 → k1 = k2) ∧
    (threadPPOrdCp isBuggy k1 < threadPPOrdCp isBuggy k2 → k1 < k2) := by
  have ⟨f1, hf1⟩ : ∃ f : Fin 16, f.val = k1 := ⟨⟨k1, hk1⟩, rfl⟩
  have ⟨f2, hf2⟩ : ∃ f : Fin 16, f.val = k2 := ⟨⟨k2, hk2⟩, rfl⟩
  subst hf1; subst hf2
  cases isBuggy <;> (revert f1 f2; decide)

private theorem threadPPOrdNoCp_strict {k1 k2 : Nat} (hk1 : k1 < 11) (hk2 : k2 < 11) :
    (threadPPOrdNoCp k1 = threadPPOrdNoCp k2 → k1 = k2) ∧
    (threadPPOrdNoCp k1 < threadPPOrdNoCp k2 → k1 < k2) := by
  have ⟨f1, hf1⟩ : ∃ f : Fin 11, f.val = k1 := ⟨⟨k1, hk1⟩, rfl⟩
  have ⟨f2, hf2⟩ : ∃ f : Fin 11, f.val = k2 := ⟨⟨k2, hk2⟩, rfl⟩
  subst hf1; subst hf2
  revert f1 f2; decide

theorem WitnessSetup.threadPP_inj (S : WitnessSetup) (t : Tid) {k1 k2 : Nat}
    (hk1 : k1 < wThreadLen S.isBuggy t) (hk2 : k2 < wThreadLen S.isBuggy t)
    {pt : ProgramPoint} (h1 : S.threadPP t k1 = some pt) (h2 : S.threadPP t k2 = some pt) :
    k1 = k2 := by
  have ho1 := (threadPP_ppOrd S t hk1 h1).2.2
  have ho2 := (threadPP_ppOrd S t hk2 h2).2.2
  have heq := ho1.symm.trans ho2
  unfold wThreadLen at hk1 hk2
  by_cases hcp : hasCp S.isBuggy t = true
  · simp only [hcp, ↓reduceIte] at hk1 hk2 heq
    have ⟨h17, h18⟩ := threadPP_not_7_8 S t hcp h1
    have ⟨h27, h28⟩ := threadPP_not_7_8 S t hcp h2
    exact (threadPPOrdCp_strict S.isBuggy hk1 hk2 h17 h18 h27 h28).1 heq
  · simp only [hcp] at hk1 hk2 heq
    exact (threadPPOrdNoCp_strict hk1 hk2).1 heq

theorem WitnessSetup.threadPP_before_lt (S : WitnessSetup) (t : Tid) {k1 k2 : Nat}
    (hk1 : k1 < wThreadLen S.isBuggy t) (hk2 : k2 < wThreadLen S.isBuggy t)
    {p1 p2 : ProgramPoint} (h1 : S.threadPP t k1 = some p1) (h2 : S.threadPP t k2 = some p2)
    (hbf : p1.before p2) : k1 < k2 := by
  obtain ⟨hp1, hs1, ho1⟩ := threadPP_ppOrd S t hk1 h1
  obtain ⟨hp2, hs2, ho2⟩ := threadPP_ppOrd S t hk2 h2
  have hlt : ppOrd p1 < ppOrd p2 := by
    unfold ProgramPoint.before at hbf
    unfold ppOrd
    rcases hbf.2 with h | ⟨heq, h⟩ <;> omega
  rw [ho1, ho2] at hlt
  unfold wThreadLen at hk1 hk2
  by_cases hcp : hasCp S.isBuggy t = true
  · simp only [hcp, ↓reduceIte] at hk1 hk2 hlt
    have ⟨h17, h18⟩ := threadPP_not_7_8 S t hcp h1
    have ⟨h27, h28⟩ := threadPP_not_7_8 S t hcp h2
    exact (threadPPOrdCp_strict S.isBuggy hk1 hk2 h17 h18 h27 h28).2 hlt
  · simp only [hcp] at hk1 hk2 hlt
    exact (threadPPOrdNoCp_strict hk1 hk2).2 hlt

theorem WitnessSetup.threadPP_thread (S : WitnessSetup) (t : Tid) {k : Nat} {pt : ProgramPoint}
    (h : S.threadPP t k = some pt) : pt.thread = thread t := by
  unfold WitnessSetup.threadPP at h
  split_ifs at h
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [WitnessSetup.threadPPCp] at h <;> (subst pt; rfl)
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [WitnessSetup.threadPPNoCp] at h <;> (subst pt; rfl)

theorem WitnessSetup.uniqueProgramPoints (S : WitnessSetup) : S.g.uniqueProgramPoints := by
  intro a b pt ha hb
  obtain ⟨t1, k1, hk1, rfl, hp1⟩ := S.programPoint_cases ha
  obtain ⟨t2, k2, hk2, rfl, hp2⟩ := S.programPoint_cases hb
  have ht : t1 = t2 := wThread_inj ((S.threadPP_thread t1 hp1).symm.trans (S.threadPP_thread t2 hp2))
  subst ht
  rw [S.threadPP_inj t1 hk1 hk2 hp1 hp2]

theorem WitnessSetup.po_rank (S : WitnessSetup) (x y : Nat) (h : S.g.po x y) :
    evRank S.isBuggy x < evRank S.isBuggy y := by
  obtain ⟨p1, p2, hp1, hp2, hbf⟩ := h
  obtain ⟨t1, k1, hk1, rfl, h1⟩ := S.programPoint_cases hp1
  obtain ⟨t2, k2, hk2, rfl, h2⟩ := S.programPoint_cases hp2
  have ht : t1 = t2 := wThread_inj ((S.threadPP_thread t1 h1).symm.trans (hbf.1.trans (S.threadPP_thread t2 h2)))
  subst ht
  have hlt : k1 < k2 := S.threadPP_before_lt t1 hk1 hk2 h1 h2 hbf
  have hdec : ∀ k, k < wThreadLen S.isBuggy t1 →
      wThreadBase S.isBuggy t1 + k < wPfxLen S.isBuggy ∧
      decodePrefix S.isBuggy (wThreadBase S.isBuggy t1 + k) = .tEv t1 k := by
    intro k hk
    cases hb : S.isBuggy <;> fin_cases t1 <;> (
      simp [wThreadBase, wThreadLen, hasCp, wPfxLen, hb] at hk ⊢
      refine ⟨by omega, ?_⟩
      simp [decodePrefix, wThreadBase, wEndId, wPfxLen]
      split_ifs <;> first | omega | rfl)
  have hdec1 := hdec k1 hk1
  have hdec2 := hdec k2 hk2
  simp only [evRank, hdec1.1, hdec1.2, hdec2.1, hdec2.2, ↓reduceIte, slotRank]
  split_ifs <;> omega

theorem WitnessSetup.ownership (S : WitnessSetup) : S.g.eventOwnership := by
  intro id ev he
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at he; injection he with he; subst he
    cases decodePrefix S.isBuggy id with
    | kStart => simp [Event.ownershipOK, Event.memory?]
    | kEnd => simp [Event.ownershipOK, Event.memory?]
    | tEv t k =>
      dsimp only
      unfold WitnessSetup.threadEv
      split_ifs
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, Event.ownershipOK, Event.memory?, EventOrigin.participant,
            startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent, cpAsyncIssueEvent,
            cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent, waitEvent, barArriveEvent,
            barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent]
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, Event.ownershipOK, Event.memory?, EventOrigin.participant,
            startEvent, paramEvent64, loadGlobalEvent, storeSharedEvent, barArriveEvent,
            barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent]
  · obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
    simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

theorem WitnessSetup.asyncIssue_cases (S : WitnessSetup) {id : Nat} {pt : ProgramPoint}
    {rec : AsyncIssueRecord} (h : S.g.asyncIssue? id = some (pt, rec)) :
    ∃ t : Tid, hasCp S.isBuggy t = true ∧ id = wCpIssueId S.isBuggy t ∧
      pt = ⟨thread t, if S.isBuggy then 15 else 21, 0, 0⟩ ∧
      rec = ⟨⟨thread t, if S.isBuggy then 15 else 21, 0⟩, .group .copy⟩ := by
  unfold ExecutionGraph.asyncIssue? at h
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at h
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at h; simp at h
    | kEnd => rw [hd] at h; simp at h
    | tEv t k =>
      rw [hd] at h
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at h
      unfold WitnessSetup.threadEv at h
      split_ifs at h with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at h
        exact ⟨t, hcp, rfl, h.1.symm, h.2.symm⟩
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at h
  · cases he : S.g.event? id with
    | none => simp [he] at h
    | some ev =>
      obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
      rw [he] at h; simp [observerEvent] at h

theorem WitnessSetup.asyncOrigin_cases (S : WitnessSetup) {id : Nat} {ev : Event SymbolicByte}
    {th : ThreadId} {inst agent slot : Nat}
    (he : S.g.event? id = some ev) (ho : ev.origin = .asynchronous th inst agent slot) :
    ∃ t : Tid, hasCp S.isBuggy t = true ∧ th = thread t ∧
      inst = (if S.isBuggy then 15 else 21) ∧ agent = 0 ∧
      ((id = wCpLoadId S.isBuggy t ∧ slot = 0) ∨ (id = wCpStoreId S.isBuggy t ∧ slot = 1)) := by
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at he; injection he with he; subst he
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at ho; simp at ho
    | kEnd => rw [hd] at ho; simp at ho
    | tEv t k =>
      rw [hd] at ho
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at ho
      unfold WitnessSetup.threadEv at ho
      split_ifs at ho with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at ho
        · exact ⟨t, hcp, ho.1.symm, ho.2.1.symm, ho.2.2.1.symm, Or.inl ⟨rfl, ho.2.2.2.symm⟩⟩
        · exact ⟨t, hcp, ho.1.symm, ho.2.1.symm, ho.2.2.1.symm, Or.inr ⟨rfl, ho.2.2.2.symm⟩⟩
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at ho
  · obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
    simp [observerEvent] at ho

theorem WitnessSetup.ev_cpIssue (S : WitnessSetup) (t : Tid) (hcp : hasCp S.isBuggy t = true) :
    S.g.event? (wCpIssueId S.isBuggy t) = some (cpAsyncIssueEvent t (if S.isBuggy then 15 else 21)) := by
  have hlt : wCpIssueId S.isBuggy t < wPfxLen S.isBuggy := by
    cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;> decide
  rw [S.event?_lt hlt]
  cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;>
    simp [wCpIssueId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
      WitnessSetup.threadEvCp, hasCp, hb]

theorem WitnessSetup.asyncIdentities (S : WitnessSetup) : S.g.AsyncIdentityRules := by
  constructor
  · intro id pt rec h
    obtain ⟨t, _, _, rfl, rfl⟩ := S.asyncIssue_cases h
    exact ⟨rfl, rfl⟩
  · intro a b p q ra rb ha hb heq
    obtain ⟨t1, _, rfl, _, rfl⟩ := S.asyncIssue_cases ha
    obtain ⟨t2, _, rfl, _, rfl⟩ := S.asyncIssue_cases hb
    have ht : t1 = t2 := wThread_inj (congrArg AsyncIdentity.issuer heq)
    subst ht; rfl
  · intro id ev ident he hid
    cases ho : ev.origin with
    | asynchronous th inst agent slot =>
      rw [ho] at hid; simp [EventOrigin.asyncIdentity?] at hid; subst hid
      obtain ⟨t, hcp, rfl, rfl, rfl, _⟩ := S.asyncOrigin_cases he ho
      refine ⟨wCpIssueId S.isBuggy t, ⟨thread t, if S.isBuggy then 15 else 21, 0, 0⟩,
        ⟨⟨thread t, if S.isBuggy then 15 else 21, 0⟩, .group .copy⟩, ev, ?_, he, by simp [ho, EventOrigin.asyncIdentity?]⟩
      simp [ExecutionGraph.asyncIssue?, S.ev_cpIssue t hcp, cpAsyncIssueEvent]
    | program _ | boundary _ | observer _ => rw [ho] at hid; simp [EventOrigin.asyncIdentity?] at hid

theorem WitnessSetup.uniqueAsyncOrigins (S : WitnessSetup) : S.g.uniqueAsyncOrigins := by
  intro a b ea eb th inst agent slot ha hb hoa hob
  obtain ⟨t1, _, ht1, _, _, hc1⟩ := S.asyncOrigin_cases ha hoa
  obtain ⟨t2, _, ht2, _, _, hc2⟩ := S.asyncOrigin_cases hb hob
  have ht : t1 = t2 := wThread_inj (ht1.symm.trans ht2)
  subst ht
  rcases hc1 with ⟨rfl, hs1⟩ | ⟨rfl, hs1⟩ <;> rcases hc2 with ⟨rfl, hs2⟩ | ⟨rfl, hs2⟩ <;>
    first | rfl | omega

theorem WitnessSetup.ev_barArr (S : WitnessSetup) (t : Tid) :
    S.g.event? (wBarArrId S.isBuggy t) =
      some (barArriveEvent t (if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17)) := by
  have hlt : wBarArrId S.isBuggy t < wPfxLen S.isBuggy := by
    cases hb : S.isBuggy <;> fin_cases t <;> decide
  rw [S.event?_lt hlt]
  cases hb : S.isBuggy <;> fin_cases t <;>
    simp [wBarArrId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
      WitnessSetup.threadEvCp, WitnessSetup.threadEvNoCp, hasCp, hb]

theorem WitnessSetup.ev_barRet (S : WitnessSetup) (t : Tid) :
    S.g.event? (wBarRetId S.isBuggy t) =
      some (barReturnEvent t (if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17)) := by
  have hlt : wBarRetId S.isBuggy t < wPfxLen S.isBuggy := by
    cases hb : S.isBuggy <;> fin_cases t <;> decide
  rw [S.event?_lt hlt]
  cases hb : S.isBuggy <;> fin_cases t <;>
    simp [wBarRetId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
      WitnessSetup.threadEvCp, WitnessSetup.threadEvNoCp, hasCp, hb]

theorem WitnessSetup.barArr_cases (S : WitnessSetup) {id : Nat} {pt : ProgramPoint}
    {use : BarrierUse} (h : S.g.barrierArrival? id = some (pt, use)) :
    ∃ t : Tid, id = wBarArrId S.isBuggy t ∧
      pt = ⟨thread t, if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17, 0, 0⟩ ∧
      use = ⟨0, none, true⟩ := by
  obtain ⟨ev, he, ho, hk⟩ := S.g.arrival_info id pt use h
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at he; injection he with he; subst he
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at hk; simp at hk
    | kEnd => rw [hd] at hk; simp at hk
    | tEv t k =>
      rw [hd] at ho hk
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at ho hk
      unfold WitnessSetup.threadEv at ho hk
      split_ifs at ho hk with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at hk
        simp [WitnessSetup.threadEvCp, barArriveEvent] at ho
        exact ⟨t, by simp [wBarArrId, hcp], by simp [hcp, ho.symm], hk.symm⟩
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at hk
        simp [WitnessSetup.threadEvNoCp, barArriveEvent] at ho
        exact ⟨t, by simp [wBarArrId, hcp], by simp [hcp, ho.symm], hk.symm⟩
  · obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
    simp [observerEvent] at hk

theorem WitnessSetup.barRet_cases (S : WitnessSetup) {id : Nat} {pt : ProgramPoint}
    {use : BarrierUse} (h : S.g.barrierReturn? id = some (pt, use)) :
    ∃ t : Tid, id = wBarRetId S.isBuggy t ∧
      pt = ⟨thread t, if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17, 1, 1⟩ ∧
      use = ⟨0, none, true⟩ := by
  obtain ⟨ev, he, ho, hk⟩ := S.g.return_info id pt use h
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at he; injection he with he; subst he
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at hk; simp at hk
    | kEnd => rw [hd] at hk; simp at hk
    | tEv t k =>
      rw [hd] at ho hk
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at ho hk
      unfold WitnessSetup.threadEv at ho hk
      split_ifs at ho hk with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at hk
        simp [WitnessSetup.threadEvCp, barReturnEvent] at ho
        exact ⟨t, by simp [wBarRetId, hcp], by simp [hcp, ho.symm], hk.symm⟩
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at hk
        simp [WitnessSetup.threadEvNoCp, barReturnEvent] at ho
        exact ⟨t, by simp [wBarRetId, hcp], by simp [hcp, ho.symm], hk.symm⟩
  · obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
    simp [observerEvent] at hk

theorem WitnessSetup.barriers_ok (S : WitnessSetup) :
    S.g.FullCTABarrierRules geometry S.witness.barriers := by
  have hpo_ar : ∀ t : Tid, S.g.po (wBarArrId S.isBuggy t) (wBarRetId S.isBuggy t) := by
    intro t
    refine ⟨⟨thread t, if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17, 0, 0⟩,
      ⟨thread t, if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17, 1, 1⟩,
      ?_, ?_, rfl, Or.inr ⟨rfl, show 0 < 1 by decide⟩⟩
    · simp [ExecutionGraph.programPoint, S.ev_barArr t, barArriveEvent, Event.programPoint, EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint, S.ev_barRet t, barReturnEvent, Event.programPoint, EventOrigin.programPoint]
  constructor
  · intro a pt use h; obtain ⟨_, _, _, rfl⟩ := S.barArr_cases h; decide
  · intro ret pt use h
    obtain ⟨t, rfl, rfl, rfl⟩ := S.barRet_cases h
    refine ⟨wBarArrId S.isBuggy t,
      ⟨⟨thread t, if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17, 0, 0⟩,
        ⟨0, none, true⟩, ?_, rfl, rfl, rfl⟩, hpo_ar t⟩
    simp [ExecutionGraph.barrierArrival?, S.ev_barArr t, barArriveEvent, Event.barrierArrival?]
  · intro a b pa pb ua ub ha hb hth _ _
    obtain ⟨t1, rfl, rfl, _⟩ := S.barArr_cases ha
    obtain ⟨t2, rfl, rfl, _⟩ := S.barArr_cases hb
    have := wThread_inj hth; subst this; rfl
  · intro a b pa pb ua ub ha hb hth _ hpo
    obtain ⟨t1, rfl, rfl, _⟩ := S.barArr_cases ha
    obtain ⟨t2, rfl, rfl, _⟩ := S.barArr_cases hb
    have := wThread_inj hth; subst this
    exact False.elim (S.g.po_irreflexive _ hpo)
  · intro ret pt use h _ th hmem _
    obtain ⟨_, _, _, rfl⟩ := S.barRet_cases h
    have ht : ∃ t : Tid, th = thread t := by
      have htc : geometry.threads = [thread 0, thread 1, thread 2, thread 3] := by decide
      rw [htc] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨t, rfl⟩ := ht
    refine Or.inl ⟨wBarArrId S.isBuggy t,
      ⟨thread t, if hasCp S.isBuggy t then (if S.isBuggy then 18 else 25) else 17, 0, 0⟩,
      ⟨0, none, true⟩, ?_, rfl, rfl, rfl⟩
    simp [ExecutionGraph.barrierArrival?, S.ev_barArr t, barArriveEvent, Event.barrierArrival?]
  · intro ret pt use n h hn
    obtain ⟨_, _, _, rfl⟩ := S.barRet_cases h; cases hn
  · intro ret pt use h
    obtain ⟨t, rfl, rfl, rfl⟩ := S.barRet_cases h
    refine ⟨rfl, rfl, wBarArrId S.isBuggy t, ?_, rfl⟩
    simp [ExecutionGraph.barrierArrival?, S.ev_barArr t, barArriveEvent, Event.barrierArrival?]

theorem WitnessSetup.barSW_rank (S : WitnessSetup) (x y : Nat)
    (h : S.g.barrierSW S.witness.barriers x y) : evRank S.isBuggy x < evRank S.isBuggy y := by
  obtain ⟨ea, er, pa, pr, ua, ur, hea, her, hoa, hor, hka, hkr, _⟩ := h
  have ha : S.g.barrierArrival? x = some (pa, ua) := by
    simp [ExecutionGraph.barrierArrival?, hea, Event.barrierArrival?, hoa, hka]
  have hr : S.g.barrierReturn? y = some (pr, ur) := by
    simp [ExecutionGraph.barrierReturn?, her, Event.barrierReturn?, hor, hkr]
  obtain ⟨t1, rfl, _, _⟩ := S.barArr_cases ha
  obtain ⟨t2, rfl, _, _⟩ := S.barRet_cases hr
  have hr1 : evRank S.isBuggy (wBarArrId S.isBuggy t1) = 21 := by
    cases hb : S.isBuggy <;> fin_cases t1 <;> decide
  have hr2 : evRank S.isBuggy (wBarRetId S.isBuggy t2) = 30 := by
    cases hb : S.isBuggy <;> fin_cases t2 <;> decide
  omega

private theorem WitnessSetup.rank_of_kernelEnd (S : WitnessSetup) {y : Nat} {ey : Event SymbolicByte}
    (hy : S.g.event? y = some ey) (hky : ey.kind = .boundary .kernelEnd) :
    evRank S.isBuggy y = 40 := by
  have hy_lt : y < wPfxLen S.isBuggy := by
    by_contra hge; obtain ⟨_, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hge) hy; simp [observerEvent] at hky
  rw [S.event?_lt hy_lt] at hy; injection hy with hy; subst hy
  cases hd : decodePrefix S.isBuggy y with
  | kStart => rw [hd] at hky; simp at hky
  | kEnd => simp [evRank, hy_lt, hd]
  | tEv t k =>
    rw [hd] at hky; dsimp only at hky; unfold WitnessSetup.threadEv at hky
    split_ifs at hky
    · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
          storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent,
          commitEvent, waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
          storeGlobalEvent, exitEvent] at hky
    · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
        simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
          storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
          exitEvent] at hky

theorem WitnessSetup.compSW_rank (S : WitnessSetup) (x y : Nat)
    (h : S.g.completionSW x y) : evRank S.isBuggy x < evRank S.isBuggy y := by
  rcases h with ⟨ex, ey, px, _, hx, hy, _, hkx, _, hky, _⟩ |
      ⟨ex, ey, _, _, hx, hy, _, hkx, hoy, _⟩ |
      ⟨ex, ey, _, py, hx, hy, _, hkx, _, hky, _⟩ |
      ⟨ex, ey, th, inst, ag, sl, _, hx, hy, hox, _, hky, _⟩
  · have hx_lt : x < wPfxLen S.isBuggy := by
      by_contra hge; obtain ⟨_, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hge) hx; simp [observerEvent] at hkx
    have hrx : evRank S.isBuggy x = 33 := by
      rw [S.event?_lt hx_lt] at hx; injection hx with hx; subst hx
      cases hd : decodePrefix S.isBuggy x with
      | kStart => rw [hd] at hkx; simp at hkx
      | kEnd => rw [hd] at hkx; simp at hkx
      | tEv t k =>
        rw [hd] at hkx
        obtain ⟨hk_lt, _⟩ := decodePrefix_tEv_bound S.isBuggy hx_lt hd
        dsimp only at hkx; unfold WitnessSetup.threadEv at hkx
        simp only [evRank, hx_lt, hd, ↓reduceIte, slotRank]
        split_ifs at hkx with hcp
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent,
              commitEvent, waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
              storeGlobalEvent, exitEvent] at hkx
          simp [wThreadLen, hcp] at hk_lt; simp [hcp]; split_ifs <;> omega
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
              exitEvent] at hkx
          simp [wThreadLen, hcp] at hk_lt; simp [hcp]; split_ifs <;> omega
    have hry := S.rank_of_kernelEnd hy hky
    omega
  · have hrx := S.rank_of_kernelEnd hx hkx
    have hy_ge : wPfxLen S.isBuggy ≤ y := by
      by_contra hlt
      have hlt' : y < wPfxLen S.isBuggy := Nat.lt_of_not_ge hlt
      rw [S.event?_lt hlt'] at hy; injection hy with hy; subst hy
      cases hd : decodePrefix S.isBuggy y with
      | kStart => rw [hd] at hoy; simp at hoy
      | kEnd => rw [hd] at hoy; simp at hoy
      | tEv t k =>
        rw [hd] at hoy; dsimp only at hoy; unfold WitnessSetup.threadEv at hoy
        split_ifs at hoy
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent,
              commitEvent, waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
              storeGlobalEvent, exitEvent] at hoy
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
              exitEvent] at hoy
    have hry : 50 ≤ evRank S.isBuggy y := by
      simp [evRank, Nat.not_lt.mpr hy_ge]
    omega
  · have hx_lt : x < wPfxLen S.isBuggy := by
      by_contra hge; obtain ⟨_, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hge) hx; simp [observerEvent] at hkx
    have hy_lt : y < wPfxLen S.isBuggy := by
      by_contra hge; obtain ⟨_, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hge) hy; simp [observerEvent] at hky
    have hrx : evRank S.isBuggy x = 0 := by
      rw [S.event?_lt hx_lt] at hx; injection hx with hx; subst hx
      cases hd : decodePrefix S.isBuggy x with
      | kStart => simp [evRank, hx_lt, hd]
      | kEnd => rw [hd] at hkx; simp at hkx
      | tEv t k =>
        rw [hd] at hkx; dsimp only at hkx; unfold WitnessSetup.threadEv at hkx
        split_ifs at hkx
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent,
              commitEvent, waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
              storeGlobalEvent, exitEvent] at hkx
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
              exitEvent] at hkx
    have hry : evRank S.isBuggy y = 10 := by
      rw [S.event?_lt hy_lt] at hy; injection hy with hy; subst hy
      cases hd : decodePrefix S.isBuggy y with
      | kStart => rw [hd] at hky; simp at hky
      | kEnd => rw [hd] at hky; simp at hky
      | tEv t k =>
        rw [hd] at hky; dsimp only at hky; unfold WitnessSetup.threadEv at hky
        simp only [evRank, hy_lt, hd, ↓reduceIte, slotRank]
        split_ifs at hky with hcp
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent,
              commitEvent, waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
              storeGlobalEvent, exitEvent] at hky
          simp [hcp]
        · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
            simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
              storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
              exitEvent] at hky
          simp [hcp]
    omega
  · obtain ⟨t, hcp, _, _, _, hslot⟩ := S.asyncOrigin_cases hx hox
    have hry := S.rank_of_kernelEnd hy hky
    have hrx : evRank S.isBuggy x ≤ 18 := by
      rcases hslot with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        (cases hb : S.isBuggy <;> fin_cases t <;> simp [hasCp, hb] at hcp <;> decide)
    omega

theorem WitnessSetup.asyncIssueOrder_rank (S : WitnessSetup) (x y : Nat)
    (h : S.g.asyncIssueOrder x y) : evRank S.isBuggy x < evRank S.isBuggy y := by
  obtain ⟨⟨pt, rec, ev, his, he, hid⟩, _, _, _, _, _⟩ := h
  obtain ⟨t1, hcp1, rfl, _, rfl⟩ := S.asyncIssue_cases his
  cases ho : ev.origin with
  | asynchronous th inst agent slot =>
    rw [ho] at hid; simp [EventOrigin.asyncIdentity?] at hid
    obtain ⟨t2, _, rfl, _, _, hslot⟩ := S.asyncOrigin_cases he ho
    have ht : t1 = t2 := wThread_inj hid.1.symm
    subst ht
    rcases hslot with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      (cases hb : S.isBuggy <;> fin_cases t1 <;> simp [hasCp, hb] at hcp1 <;> decide)
  | program _ | boundary _ | observer _ => rw [ho] at hid; simp [EventOrigin.asyncIdentity?] at hid

theorem WitnessSetup.copyReadWriteOrder_rank (S : WitnessSetup) (x y : Nat)
    (h : S.g.copyReadWriteOrder x y) : evRank S.isBuggy x < evRank S.isBuggy y := by
  obtain ⟨issue, pt, rec, rop, wop, his, _, heff1, heff2, hne, hmr, hrr, hmw, hww⟩ := h
  obtain ⟨t, hcp, rfl, _, rfl⟩ := S.asyncIssue_cases his
  obtain ⟨_, _, e1, his1, he1, hid1⟩ := heff1
  obtain ⟨_, _, e2, his2, he2, hid2⟩ := heff2
  cases ho1 : e1.origin with
  | asynchronous th1 inst1 ag1 sl1 =>
    cases ho2 : e2.origin with
    | asynchronous th2 inst2 ag2 sl2 =>
      obtain ⟨t1, _, rfl, _, _, hs1⟩ := S.asyncOrigin_cases he1 ho1
      obtain ⟨t2, _, rfl, _, _, hs2⟩ := S.asyncOrigin_cases he2 ho2
      rw [his] at his1 his2; injection his1 with h1; injection his2 with h2
      have h1' : _ = _ := congrArg Prod.snd h1.symm
      have h2' : _ = _ := congrArg Prod.snd h2.symm
      dsimp only at h1' h2'
      rw [ho1] at hid1; rw [ho2] at hid2
      rw [h1'] at hid1; rw [h2'] at hid2
      simp [EventOrigin.asyncIdentity?] at hid1 hid2
      have ht1 : t1 = t := wThread_inj hid1.1
      have ht2 : t2 = t := wThread_inj hid2.1
      subst ht1; subst ht2
      rcases hs1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rcases hs2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd rfl hne
        · cases hb : S.isBuggy <;> fin_cases t2 <;> simp [hasCp, hb] at hcp <;> decide
      · have hst : S.g.event? (wCpStoreId S.isBuggy t2) =
            some (cpAsyncStoreEvent t2 t2 (if S.isBuggy then 15 else 21) (integerBytes 4 (S.s0 t2))) := by
          have hlt : wCpStoreId S.isBuggy t2 < wPfxLen S.isBuggy := by
            cases hb : S.isBuggy <;> fin_cases t2 <;> simp [hasCp, hb] at hcp <;> decide
          rw [S.event?_lt hlt]
          cases hb : S.isBuggy <;> fin_cases t2 <;> simp [hasCp, hb] at hcp <;>
            simp [wCpStoreId, wThreadBase, wEndId, wPfxLen, decodePrefix, WitnessSetup.threadEv,
              WitnessSetup.threadEvCp, hasCp, hb]
        simp [ExecutionGraph.memory?, hst, cpAsyncStoreEvent, Event.memory?] at hmr
        subst rop; simp at hrr
    | program _ | boundary _ | observer _ => rw [ho2] at hid2; simp [EventOrigin.asyncIdentity?] at hid2
  | program _ | boundary _ | observer _ => rw [ho1] at hid1; simp [EventOrigin.asyncIdentity?] at hid1

theorem WitnessSetup.asyncWait_cases (S : WitnessSetup) {id : Nat} {pt : ProgramPoint}
    {w : AsyncWait} (h : S.g.asyncWait? id = some (pt, w)) :
    ∃ t : Tid, hasCp S.isBuggy t = true ∧ id = wWaitId S.isBuggy t := by
  unfold ExecutionGraph.asyncWait? at h
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at h
    cases hd : decodePrefix S.isBuggy id with
    | kStart => rw [hd] at h; simp at h
    | kEnd => rw [hd] at h; simp at h
    | tEv t k =>
      rw [hd] at h
      obtain ⟨_, rfl⟩ := decodePrefix_tEv_bound S.isBuggy hlt hd
      dsimp only at h
      unfold WitnessSetup.threadEv at h
      split_ifs at h with hcp
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
            waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at h
        exact ⟨t, hcp, rfl⟩
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, startEvent, paramEvent64, loadGlobalEvent,
            storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
            exitEvent] at h
  · cases he : S.g.event? id with
    | none => simp [he] at h
    | some ev =>
      obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
      rw [he] at h; simp [observerEvent] at h

theorem WitnessSetup.groupCompletionOrder_rank (S : WitnessSetup) (x y : Nat)
    (h : S.g.groupCompletionOrder x y) : evRank S.isBuggy x < evRank S.isBuggy y := by
  obtain ⟨issue, pt, wr, op, _, ⟨_, _, ev, his, he, hid⟩, hwt, _, _⟩ := h
  obtain ⟨t1, hcp1, rfl, _, rfl⟩ := S.asyncIssue_cases his
  obtain ⟨t2, hcp2, rfl⟩ := S.asyncWait_cases hwt
  cases ho : ev.origin with
  | asynchronous th inst ag sl =>
    obtain ⟨t3, hcp3, rfl, _, _, hs3⟩ := S.asyncOrigin_cases he ho
    rw [ho] at hid; simp [EventOrigin.asyncIdentity?] at hid
    have h13 : t3 = t1 := wThread_inj hid.1
    subst h13
    have hr1 : evRank S.isBuggy x = 17 ∨ evRank S.isBuggy x = 18 := by
      rcases hs3 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · left; cases hb : S.isBuggy <;> fin_cases t3 <;> simp [hasCp, hb] at hcp3 <;> decide
      · right; cases hb : S.isBuggy <;> fin_cases t3 <;> simp [hasCp, hb] at hcp3 <;> decide
    have hr2 : evRank S.isBuggy (wWaitId S.isBuggy t2) = 20 := by
      cases hb : S.isBuggy <;> fin_cases t2 <;> simp [hasCp, hb] at hcp2 <;> decide
    omega
  | program _ | boundary _ | observer _ => rw [ho] at hid; simp [EventOrigin.asyncIdentity?] at hid

end Cutlass.Bug0001CpAsyncScale
