import cutlass.Bug0001CpAsyncScale.CorrectnessProof
import cutlass.Bug0001CpAsyncScale.SourceProof
import cutlass.Bug0001CpAsyncScale.WitnessBase

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

def hasCp (isBuggy : Bool) (t : Tid) : Bool :=
  isBuggy || decide (t.val < 2)

def wThreadBase (isBuggy : Bool) : Tid → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 17
  | ⟨2, _⟩ => 33
  | ⟨3, _⟩ => if isBuggy then 49 else 44

def wThreadLen (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then 16 else 11

def wPfxLen (isBuggy : Bool) : Nat :=
  if isBuggy then 66 else 56

def wStSmemId (isBuggy : Bool) (t : Tid) : Nat := wThreadBase isBuggy t + 5
def wCpIssueId (isBuggy : Bool) (t : Tid) : Nat := wThreadBase isBuggy t + 6
def wCpLoadId (isBuggy : Bool) (t : Tid) : Nat := wThreadBase isBuggy t + 7
def wCpStoreId (isBuggy : Bool) (t : Tid) : Nat := wThreadBase isBuggy t + 8
def wCommitId (isBuggy : Bool) (t : Tid) : Nat := wThreadBase isBuggy t + 9
def wWaitId (isBuggy : Bool) (t : Tid) : Nat := wThreadBase isBuggy t + 10
def wBarArrId (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then wThreadBase isBuggy t + 11 else wThreadBase isBuggy t + 6
def wBarRetId (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then wThreadBase isBuggy t + 12 else wThreadBase isBuggy t + 7
def wLdSmemId (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then wThreadBase isBuggy t + 13 else wThreadBase isBuggy t + 8
def wStOutId (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then wThreadBase isBuggy t + 14 else wThreadBase isBuggy t + 9
def wExitId (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then wThreadBase isBuggy t + 15 else wThreadBase isBuggy t + 10
def wLatestSmemId (isBuggy : Bool) (t : Tid) : Nat :=
  if hasCp isBuggy t then wCpStoreId isBuggy t else wStSmemId isBuggy t

def wEndId (isBuggy : Bool) : Nat := wPfxLen isBuggy - 1

inductive PrefixSlot where
  | kStart
  | tEv (t : Tid) (k : Nat)
  | kEnd
  deriving DecidableEq

def decodePrefix (isBuggy : Bool) (id : Nat) : PrefixSlot :=
  if id = 0 then .kStart
  else if id < 17 then .tEv 0 (id - 1)
  else if id < 33 then .tEv 1 (id - 17)
  else if id < wThreadBase isBuggy 3 then .tEv 2 (id - 33)
  else if id < wEndId isBuggy then .tEv 3 (id - wThreadBase isBuggy 3)
  else .kEnd

def slotRank (isBuggy : Bool) (t : Tid) (k : Nat) : Nat :=
  if hasCp isBuggy t then
    if k < 12 then 10 + k else 18 + k
  else
    if k < 6 then 10 + k else if k = 6 then 21 else 23 + k

def evRank (isBuggy : Bool) (id : Nat) : Nat :=
  if id < wPfxLen isBuggy then
    match decodePrefix isBuggy id with
    | .kStart => 0
    | .tEv t k => slotRank isBuggy t k
    | .kEnd => 40
  else 50 + (id - wPfxLen isBuggy)

theorem wThread_inj {t1 t2 : Tid} (h : thread t1 = thread t2) : t1 = t2 := by
  fin_cases t1 <;> fin_cases t2 <;>
    simp [thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear] at h ⊢

def witnessOracle (isBuggy : Bool) (t : Tid)
    (prevVal : Word32) (cpBytes : Fin 4 → SymbolicByte) (readVal : Word32) : Oracle :=
  fun q =>
    if q = 0 then .scalar (.bits 32 prevVal)
    else if hasCp isBuggy t then
      if q = 1 then .bytes 4 cpBytes else .scalar (.bits 32 readVal)
    else .scalar (.bits 32 readVal)

def finalSmemVal (isBuggy : Bool) (s0 prevSmem : Fin 4 → Word32) (t : Tid) : Word32 :=
  if hasCp isBuggy t then s0 t else prevSmem t

def witnessObsMem (isBuggy : Bool) (initial : InitialMemory)
    (s0 prevSmem : Fin 4 → Word32) : InitialMemory :=
  fun byte =>
    if h2 : byte.allocation = 2 ∧ byte.offset < 16 then
      integerBytes 4 (finalSmemVal isBuggy s0 prevSmem ⟨byte.offset / 4, by omega⟩)
        ⟨byte.offset % 4, by omega⟩
    else initial byte

def witnessThreadEvents (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (isBuggy : Bool) (s0 prevSmem : Fin 4 → Word32) (t : Tid) : List (Event SymbolicByte) :=
  if isBuggy then
    buggyThreadEvents p noWrap t (prevSmem t) (integerBytes 4 (s0 t))
      (finalSmemVal true s0 prevSmem (peerTid t))
  else
    fixedThreadEvents p noWrap t (prevSmem t) (integerBytes 4 (s0 t))
      (finalSmemVal false s0 prevSmem (peerTid t))

def witnessPrefix (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (isBuggy : Bool) (s0 prevSmem : Fin 4 → Word32) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
    witnessThreadEvents p noWrap isBuggy s0 prevSmem 0 ++
    witnessThreadEvents p noWrap isBuggy s0 prevSmem 1 ++
    witnessThreadEvents p noWrap isBuggy s0 prevSmem 2 ++
    witnessThreadEvents p noWrap isBuggy s0 prevSmem 3 ++
    [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]

theorem witnessPrefix_length (p : Params) (noWrap : ∀ buf, p.base buf + 16 ≤ 2 ^ 64)
    (isBuggy : Bool) (s0 prevSmem : Fin 4 → Word32) :
    (witnessPrefix p noWrap isBuggy s0 prevSmem).length = wPfxLen isBuggy := by
  cases isBuggy <;>
    simp [witnessPrefix, witnessThreadEvents, buggyThreadEvents, fixedThreadEvents,
      fixedThreadEventsLow, fixedThreadEventsHigh, wPfxLen]

structure WitnessSetup where
  prog : List Instruction
  p : Params
  profile : MachineProfile
  initial : InitialMemory
  s0 : Fin 4 → Word32
  prevSmem : Fin 4 → Word32
  isBuggy : Bool
  pre : Pre p initial s0 prevSmem
  exec : ExecutionCandidate ⟨prog, geometry, profile, memory p, initial⟩
  hcomp : exec.Complete
  hev : ∀ t : Tid, exec.threadEvents (coord t) =
    witnessThreadEvents p pre.noWrap isBuggy s0 prevSmem t

def WitnessSetup.kernel (S : WitnessSetup) : KernelLaunch :=
  ⟨S.prog, geometry, S.profile, memory S.p, S.initial⟩

def WitnessSetup.obsMem (S : WitnessSetup) : InitialMemory :=
  witnessObsMem S.isBuggy S.initial S.s0 S.prevSmem

def WitnessSetup.obs (S : WitnessSetup) : ObservedExecution S.kernel :=
  ⟨S.exec, observationDomain S.p S.pre.noWrap S.pre.disjoint, S.obsMem⟩

def WitnessSetup.pfx (S : WitnessSetup) : List (Event SymbolicByte) :=
  witnessPrefix S.p S.pre.noWrap S.isBuggy S.s0 S.prevSmem

def WitnessSetup.threadEvCp (S : WitnessSetup) (t : Tid) : Nat → Event SymbolicByte
  | 0 => startEvent t
  | 1 => paramEvent64 t 1 0 (by decide) (BitVec.ofNat 64 S.p.stage0)
  | 2 => paramEvent64 t 2 8 (by decide) (BitVec.ofNat 64 S.p.prevSmem)
  | 3 => paramEvent64 t 3 16 (by decide) (BitVec.ofNat 64 S.p.out)
  | 4 => loadGlobalEvent S.p t .prevSmem t (S.pre.noWrap .prevSmem) 9 (S.prevSmem t)
  | 5 => storeSharedEvent t t 13 (S.prevSmem t)
  | 6 => cpAsyncIssueEvent t (if S.isBuggy then 15 else 21)
  | 7 => cpAsyncLoadEvent S.p t .stage0 t (S.pre.noWrap .stage0)
      (if S.isBuggy then 15 else 21) (integerBytes 4 (S.s0 t))
  | 8 => cpAsyncStoreEvent t t (if S.isBuggy then 15 else 21) (integerBytes 4 (S.s0 t))
  | 9 => commitEvent t ((if S.isBuggy then 15 else 21) + 1)
  | 10 => waitEvent t ((if S.isBuggy then 15 else 21) + 2)
  | 11 => barArriveEvent t (if S.isBuggy then 18 else 25)
  | 12 => barReturnEvent t (if S.isBuggy then 18 else 25)
  | 13 => loadSharedEvent t (peerTid t) (if S.isBuggy then 21 else 29)
      (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t))
  | 14 => storeGlobalEvent S.p t .out (peerTid t) (S.pre.noWrap .out)
      (if S.isBuggy then 24 else 34) (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t))
  | _ => exitEvent t (if S.isBuggy then 25 else 35)

def WitnessSetup.threadEvNoCp (S : WitnessSetup) (t : Tid) : Nat → Event SymbolicByte
  | 0 => startEvent t
  | 1 => paramEvent64 t 1 0 (by decide) (BitVec.ofNat 64 S.p.stage0)
  | 2 => paramEvent64 t 2 8 (by decide) (BitVec.ofNat 64 S.p.prevSmem)
  | 3 => paramEvent64 t 3 16 (by decide) (BitVec.ofNat 64 S.p.out)
  | 4 => loadGlobalEvent S.p t .prevSmem t (S.pre.noWrap .prevSmem) 9 (S.prevSmem t)
  | 5 => storeSharedEvent t t 13 (S.prevSmem t)
  | 6 => barArriveEvent t 17
  | 7 => barReturnEvent t 17
  | 8 => loadSharedEvent t (peerTid t) 21 (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t))
  | 9 => storeGlobalEvent S.p t .out (peerTid t) (S.pre.noWrap .out) 26
      (finalSmemVal S.isBuggy S.s0 S.prevSmem (peerTid t))
  | _ => exitEvent t 27

def WitnessSetup.threadEv (S : WitnessSetup) (t : Tid) (k : Nat) : Event SymbolicByte :=
  if hasCp S.isBuggy t then S.threadEvCp t k else S.threadEvNoCp t k

theorem WitnessSetup.threadEvents_getElem? (S : WitnessSetup) (t : Tid) (k : Nat)
    (hk : k < wThreadLen S.isBuggy t) :
    (witnessThreadEvents S.p S.pre.noWrap S.isBuggy S.s0 S.prevSmem t)[k]? = some (S.threadEv t k) := by
  cases hb : S.isBuggy <;> fin_cases t
  all_goals
    simp only [wThreadLen, hasCp, hb, Bool.true_or, Bool.false_or, ↓reduceIte] at hk
    try simp only [decide_true, ↓reduceIte] at hk
    try simp only [decide_false, ↓reduceIte] at hk
    have ⟨kf, hkf⟩ : ∃ kf : Fin _, kf.val = k := ⟨⟨k, hk⟩, rfl⟩
    subst hkf
    fin_cases kf <;>
      simp [witnessThreadEvents, buggyThreadEvents, fixedThreadEvents, fixedThreadEventsLow,
        fixedThreadEventsHigh, WitnessSetup.threadEv, WitnessSetup.threadEvCp,
        WitnessSetup.threadEvNoCp, hasCp, hb]

theorem WitnessSetup.pfx_getElem? (S : WitnessSetup) {id : Nat} (hlt : id < wPfxLen S.isBuggy) :
    S.pfx[id]? = some (match decodePrefix S.isBuggy id with
      | .kStart => ⟨.boundary geometry.launch, .boundary .kernelStart⟩
      | .tEv t k => S.threadEv t k
      | .kEnd => ⟨.boundary geometry.launch, .boundary .kernelEnd⟩) := by
  have hl0 : (witnessThreadEvents S.p S.pre.noWrap S.isBuggy S.s0 S.prevSmem 0).length = 16 := by
    cases S.isBuggy <;> simp [witnessThreadEvents, buggyThreadEvents, fixedThreadEvents, fixedThreadEventsLow]
  have hl1 : (witnessThreadEvents S.p S.pre.noWrap S.isBuggy S.s0 S.prevSmem 1).length = 16 := by
    cases S.isBuggy <;> simp [witnessThreadEvents, buggyThreadEvents, fixedThreadEvents, fixedThreadEventsLow]
  have hl2 : (witnessThreadEvents S.p S.pre.noWrap S.isBuggy S.s0 S.prevSmem 2).length =
      wThreadLen S.isBuggy 2 := by
    cases S.isBuggy <;> simp [witnessThreadEvents, buggyThreadEvents, fixedThreadEvents, fixedThreadEventsHigh, wThreadLen, hasCp]
  have hl3 : (witnessThreadEvents S.p S.pre.noWrap S.isBuggy S.s0 S.prevSmem 3).length =
      wThreadLen S.isBuggy 3 := by
    cases S.isBuggy <;> simp [witnessThreadEvents, buggyThreadEvents, fixedThreadEvents, fixedThreadEventsHigh, wThreadLen, hasCp]
  have hbase3 : wThreadBase S.isBuggy 3 = 33 + wThreadLen S.isBuggy 2 := by
    cases S.isBuggy <;> decide
  have hend : wEndId S.isBuggy = wThreadBase S.isBuggy 3 + wThreadLen S.isBuggy 3 := by
    cases S.isBuggy <;> decide
  have hplen : wPfxLen S.isBuggy = wEndId S.isBuggy + 1 := by cases S.isBuggy <;> decide
  unfold WitnessSetup.pfx witnessPrefix decodePrefix
  by_cases h0 : id = 0
  · subst h0; simp
  · by_cases h1 : id < 17
    · simp only [h0, h1, ↓reduceIte]
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_singleton]
      rw [List.getElem?_append_left (by omega)]
      exact S.threadEvents_getElem? 0 (id - 1) (by cases S.isBuggy <;> simp [wThreadLen, hasCp] <;> omega)
    · by_cases h2 : id < 33
      · simp only [h0, h1, h2, ↓reduceIte]
        rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_singleton]
        rw [List.getElem?_append_right (by omega), hl0]
        rw [List.getElem?_append_left (by omega)]
        have heq : id - 1 - 16 = id - 17 := by omega
        rw [heq]
        exact S.threadEvents_getElem? 1 (id - 17) (by cases S.isBuggy <;> simp [wThreadLen, hasCp] <;> omega)
      · by_cases h3 : id < wThreadBase S.isBuggy 3
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
          rw [List.getElem?_append_right (by simp; omega)]
          simp only [List.length_singleton]
          rw [List.getElem?_append_right (by omega), hl0]
          rw [List.getElem?_append_right (by omega), hl1]
          rw [List.getElem?_append_left (by omega)]
          have heq : id - 1 - 16 - 16 = id - 33 := by omega
          rw [heq]
          exact S.threadEvents_getElem? 2 (id - 33) (by omega)
        · by_cases h4 : id < wEndId S.isBuggy
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
            rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.length_singleton]
            rw [List.getElem?_append_right (by omega), hl0]
            rw [List.getElem?_append_right (by omega), hl1]
            rw [List.getElem?_append_right (by omega), hl2]
            rw [List.getElem?_append_left (by omega)]
            have heq : id - 1 - 16 - 16 - wThreadLen S.isBuggy 2 = id - wThreadBase S.isBuggy 3 := by omega
            rw [heq]
            exact S.threadEvents_getElem? 3 (id - wThreadBase S.isBuggy 3) (by omega)
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
            rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.length_singleton]
            rw [List.getElem?_append_right (by omega), hl0]
            rw [List.getElem?_append_right (by omega), hl1]
            rw [List.getElem?_append_right (by omega), hl2]
            rw [List.getElem?_append_right (by omega), hl3]
            have heq : id - 1 - 16 - 16 - wThreadLen S.isBuggy 2 - wThreadLen S.isBuggy 3 = 0 := by omega
            rw [heq]; rfl

theorem decodePrefix_tEv_bound (isBuggy : Bool) {id : Nat} (hlt : id < wPfxLen isBuggy)
    {t : Tid} {k : Nat} (hd : decodePrefix isBuggy id = .tEv t k) :
    k < wThreadLen isBuggy t ∧ id = wThreadBase isBuggy t + k := by
  unfold decodePrefix at hd
  cases isBuggy <;> (
    split_ifs at hd with h0 h1 h2 h3 h4 <;> cases hd <;>
      simp [wThreadBase, wThreadLen, hasCp, wEndId, wPfxLen] at * <;> omega)

def WitnessSetup.selected_rf (S : WitnessSetup) (byte : PhysicalByte)
    (src : WriteSource) (r : Nat) : Prop :=
  (S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)).toByteGraph.readsByte r byte ∧
  ((byte.allocation = 0 ∨ byte.allocation = 1 ∨ byte.allocation = 4) ∧ src = .initial ∨
   (∃ t : Tid, byte.allocation = 3 ∧ 4 * t.val ≤ byte.offset ∧ byte.offset < 4 * t.val + 4 ∧
      src = .event (wLatestSmemId S.isBuggy t)) ∨
   (∃ t : Tid, byte.allocation = 2 ∧ 4 * (peerTid t).val ≤ byte.offset ∧ byte.offset < 4 * (peerTid t).val + 4 ∧
      src = .event (wStOutId S.isBuggy t)))

def WitnessSetup.rf (S : WitnessSetup) (byte : PhysicalByte) (src : WriteSource) (r : Nat) : Prop :=
  S.selected_rf byte src r

def WitnessSetup.co (S : WitnessSetup) (byte : PhysicalByte) (a b : WriteSource) : Prop :=
  (∃ w v, b = .event w ∧ a = .initial ∧
    (S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)).toByteGraph.writes w byte v) ∨
  (∃ t : Tid, hasCp S.isBuggy t = true ∧ byte.allocation = 3 ∧
    4 * t.val ≤ byte.offset ∧ byte.offset < 4 * t.val + 4 ∧
    a = .event (wStSmemId S.isBuggy t) ∧ b = .event (wCpStoreId S.isBuggy t))

def WitnessSetup.witness (S : WitnessSetup) : ConsistencyWitness where
  hardware := .empty
  rf := S.rf
  co := S.co
  sc := fun _ _ => False
  barriers := ⟨fun _ => 0⟩
  mbarriers := ExecutionGraph.emptyMBarrierMatching
  shuffles := ⟨fun _ => 0⟩
  mma := ⟨fun _ => 0⟩
  ldMatrix := ⟨fun _ => 0⟩
  wgmma := ⟨fun _ => 0⟩
  wgmmaControls := ⟨fun _ => 0⟩

noncomputable def WitnessSetup.g (S : WitnessSetup) : ExecutionGraph SymbolicByte :=
  S.witness.graph (.single S.obs)

theorem WitnessSetup.events_eq (S : WitnessSetup) :
    S.g.events = S.pfx ++ S.obs.observerEvents := by
  dsimp only [WitnessSetup.g, WitnessSetup.witness, ConsistencyWitness.graph,
    ObservedExecution.toGraph, ObservedExecution.events, ExecutionCandidate.events,
    WitnessSetup.obs, WitnessSetup.kernel]
  have htc : geometry.threadCoords = [coord 0, coord 1, coord 2, coord 3] := by decide
  rw [htc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h0 := S.hev 0; have h1 := S.hev 1; have h2 := S.hev 2; have h3 := S.hev 3
  change ([⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
      (S.exec.threadEvents (coord 0) ++ (S.exec.threadEvents (coord 1) ++
      (S.exec.threadEvents (coord 2) ++ S.exec.threadEvents (coord 3)))) ++
      [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]) ++ S.obs.observerEvents = _
  rw [h0, h1, h2, h3]
  simp [WitnessSetup.pfx, witnessPrefix, List.append_assoc]
  rfl

theorem WitnessSetup.event?_lt (S : WitnessSetup) {id : Nat} (hlt : id < wPfxLen S.isBuggy) :
    S.g.event? id = some (match decodePrefix S.isBuggy id with
      | .kStart => ⟨.boundary geometry.launch, .boundary .kernelStart⟩
      | .tEv t k => S.threadEv t k
      | .kEnd => ⟨.boundary geometry.launch, .boundary .kernelEnd⟩) := by
  simp only [ExecutionGraph.event?, S.events_eq]
  rw [List.getElem?_append_left (by rw [WitnessSetup.pfx, witnessPrefix_length]; exact hlt)]
  exact S.pfx_getElem? hlt

theorem WitnessSetup.event?_ge (S : WitnessSetup) {id : Nat} (hge : wPfxLen S.isBuggy ≤ id) :
    S.g.event? id = S.obs.observerEvents[id - wPfxLen S.isBuggy]? := by
  simp only [ExecutionGraph.event?, S.events_eq]
  rw [List.getElem?_append_right (by rw [WitnessSetup.pfx, witnessPrefix_length]; exact hge),
    WitnessSetup.pfx, witnessPrefix_length]

theorem WitnessSetup.event?_obs (S : WitnessSetup) {id : Nat} {ev : Event SymbolicByte}
    (hge : wPfxLen S.isBuggy ≤ id) (he : S.g.event? id = some ev) :
    ∃ site ∈ S.obs.domain.sites, ev = observerEvent geometry.launch site (S.obsMem site.physical) := by
  rw [S.event?_ge hge] at he
  have hmem : ev ∈ S.obs.observerEvents := List.mem_iff_getElem?.mpr ⟨id - wPfxLen S.isBuggy, he⟩
  obtain ⟨site, hs, rfl⟩ := List.mem_map.mp hmem
  exact ⟨site, hs, rfl⟩

theorem WitnessSetup.threadEv_cpBar (S : WitnessSetup) (t : Tid) (k : Nat) :
    CpBarEvent (S.threadEv t k) := by
  unfold WitnessSetup.threadEv
  split_ifs
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [WitnessSetup.threadEvCp, CpBarEvent, startEvent, paramEvent64, loadGlobalEvent,
        storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent, cpAsyncStoreEvent, commitEvent,
        waitEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent, exitEvent]
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [WitnessSetup.threadEvNoCp, CpBarEvent, startEvent, paramEvent64, loadGlobalEvent,
        storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent, storeGlobalEvent,
        exitEvent]

theorem WitnessSetup.cpBarEvents (S : WitnessSetup) : CpBarEvents S.g := by
  intro id ev he
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at he; injection he with he; subst he
    cases decodePrefix S.isBuggy id with
    | kStart => trivial
    | kEnd => trivial
    | tEv t k => exact S.threadEv_cpBar t k
  · obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
    simp [CpBarEvent, observerEvent]

theorem WitnessSetup.noRelease (S : WitnessSetup) (id : Nat) (ev : Event SymbolicByte)
    (he : S.g.event? id = some ev) : ev.hasRelease = false := by
  by_cases hlt : id < wPfxLen S.isBuggy
  · rw [S.event?_lt hlt] at he; injection he with he; subst he
    cases decodePrefix S.isBuggy id with
    | kStart => rfl
    | kEnd => rfl
    | tEv t k =>
      dsimp only
      unfold WitnessSetup.threadEv
      split_ifs
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvCp, Event.hasRelease, startEvent, paramEvent64,
            loadGlobalEvent, storeSharedEvent, cpAsyncIssueEvent, cpAsyncLoadEvent,
            cpAsyncStoreEvent, commitEvent, waitEvent, barArriveEvent, barReturnEvent,
            loadSharedEvent, storeGlobalEvent, exitEvent]
      · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
          simp [WitnessSetup.threadEvNoCp, Event.hasRelease, startEvent, paramEvent64,
            loadGlobalEvent, storeSharedEvent, barArriveEvent, barReturnEvent, loadSharedEvent,
            storeGlobalEvent, exitEvent]
  · obtain ⟨site, _, rfl⟩ := S.event?_obs (Nat.le_of_not_lt hlt) he
    rfl

end Cutlass.Bug0001CpAsyncScale
