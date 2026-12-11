import cutlass.Bug0018PipelineTail.WitnessBase

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Shared List, Coord & Observer Indexing Helpers -/

theorem threadCoord_cases (c : ThreadCoord geometry) :
    c = coord tid0 ∨ c = coord tid1 := by
  rcases c with ⟨⟨bx, by_, bz⟩, ⟨lx, ly, lz⟩⟩
  have hbx : bx = ⟨0, by decide⟩ := Fin.ext (by have := bx.isLt; simp [geometry] at this; omega)
  have hby : by_ = ⟨0, by decide⟩ := Fin.ext (by have := by_.isLt; simp [geometry] at this; omega)
  have hbz : bz = ⟨0, by decide⟩ := Fin.ext (by have := bz.isLt; simp [geometry] at this; omega)
  have hly : ly = ⟨0, by decide⟩ := Fin.ext (by have := ly.isLt; simp [geometry] at this; omega)
  have hlz : lz = ⟨0, by decide⟩ := Fin.ext (by have := lz.isLt; simp [geometry] at this; omega)
  have hlx : lx.val = 0 ∨ lx.val = 1 := by have := lx.isLt; simp [geometry] at this; omega
  subst hbx hby hbz hly hlz
  rcases hlx with h0 | h1
  · left; congr 1; congr 1; exact Fin.ext h0
  · right; congr 1; congr 1; exact Fin.ext h1

theorem producerLoopEvents_length (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (vals : Nat → Word32) (k : Nat) (hk : k ≤ 15) :
    (producerLoopEvents p aNoWrap vals k hk).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [producerLoopEvents, ih]; omega

theorem producerLoopEvents_getElem? (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (vals : Nat → Word32) (k : Nat) (hk : k ≤ 15) (m : Nat) (hm : m < 2 * k) :
    (producerLoopEvents p aNoWrap vals k hk)[m]? =
      some (if m % 2 = 0 then
        loadGlobalU32Event tid0 (p.aBase + 4 * (m / 2)) (by omega) (14 + 9 * (m / 2)) (vals (m / 2))
      else
        storeSharedU32Event tid0 weakAttrs (4 * (m / 2)) (by omega) (17 + 9 * (m / 2)) (vals (m / 2))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [producerLoopEvents]
    rw [List.getElem?_append, producerLoopEvents_length]
    by_cases hlt : m < 2 * k
    · simp only [hlt, ↓reduceIte]; exact ih (by omega) hlt
    · simp only [hlt, ↓reduceIte]
      have hcases : m = 2 * k ∨ m = 2 * k + 1 := by omega
      rcases hcases with rfl | rfl
      · have hq : (2 * k) / 2 = k := by omega
        have hr : (2 * k) % 2 = 0 := by omega
        simp [hq, hr]
      · have hq : (2 * k + 1) / 2 = k := by omega
        have hr : (2 * k + 1) % 2 = 1 := by omega
        have hsub : 2 * k + 1 - 2 * k = 1 := by omega
        simp [hq, hr, hsub]

theorem consumerTileEvents_length (s K m : Nat) (hK : K ≤ 15) (hm : m ≤ K) (w : Nat → Word32) :
    (consumerTileEvents s K hK w m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [consumerTileEvents, ih]

theorem consumerTileEvents_getElem? (s K m : Nat) (hK : K ≤ 15) (hm : m ≤ K) (w : Nat → Word32)
    (j : Nat) (hj : j < m) :
    (consumerTileEvents s K hK w m hm)[j]? =
      some (loadSharedU32Event tid1 weakAttrs (4 * j) (by omega) (consumerTileInst s K j) (w j)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [consumerTileEvents]
    rw [List.getElem?_append, consumerTileEvents_length]
    by_cases hlt : j < m
    · simp only [hlt, ↓reduceIte]; exact ih (by omega) hlt
    · have hjEq : j = m := by omega
      subst hjEq; simp

theorem fixedProducerEvents_length (p : Params) (aNoWrap : p.aBase + 64 ≤ 2^64)
    (vals : Nat → Word32) (hK : p.kTiles ≤ 15) :
    (fixedProducerEvents p aNoWrap vals hK).length = 6 + 2 * p.kTiles := by
  simp [fixedProducerEvents, producerLoopEvents_length]; omega

theorem fixedConsumerEvents_length_0 (p : Params) (outNoWrap : p.outBase + 4 ≤ 2^64)
    (hK : p.kTiles ≤ 15) (ready : Word32) (w : Nat → Word32) :
    (fixedConsumerEvents p outNoWrap hK 0 ready w).length = 7 + p.kTiles := by
  simp [fixedConsumerEvents, spinZeroEvents, consumerTileEvents_length]; omega

theorem observationSites_length (p : Params) : (observationSites p).length = 68 := by
  simp [observationSites, aSites, outSites]

def obsSiteAt (p : Params) (k : Nat) : GlobalObservationSite :=
  if k < 64 then
    ⟨⟨.global 0, BitVec.ofNat 64 (p.aBase + k)⟩, ⟨1, k⟩⟩
  else
    ⟨⟨.global 0, BitVec.ofNat 64 (p.outBase + (k - 64))⟩, ⟨2, k - 64⟩⟩

theorem observationSites_getElem? (p : Params) (k : Nat) (hk : k < 68) :
    (observationSites p)[k]? = some (obsSiteAt p k) := by
  simp only [observationSites]
  rw [List.getElem?_append]
  have hlen : (aSites p).length = 64 := by simp [aSites]
  rw [hlen]
  by_cases h64 : k < 64
  · simp only [h64, ↓reduceIte, aSites, obsSiteAt, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simp; exact h64)]
    simp
  · have hlt4 : k - 64 < 4 := by omega
    simp only [h64, ↓reduceIte, outSites, obsSiteAt, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by simp; exact hlt4)]
    simp

def resultMemory (initial : InitialMemory) (outVal : Word32) : InitialMemory :=
  fun byte =>
    if h : byte.allocation = 2 ∧ byte.offset < 4 then
      integerBytes 4 outVal ⟨byte.offset, h.2⟩
    else initial byte

/-! ### Parametric Fixed Witness (`1 ≤ kTiles ≤ 15`) -/

structure FixedSetup where
  p : Params
  profile : MachineProfile
  initial : InitialMemory
  A : Fin 16 → Word32
  pre : Pre p initial A

namespace FixedSetup

def vals (S : FixedSetup) (i : Nat) : Word32 :=
  if h : i < 16 then S.A ⟨i, h⟩ else 0#32

theorem wordSum_vals (S : FixedSetup) : wordSum S.vals S.p.kTiles = expectedSum S.A S.p.kTiles :=
  wordSum_eq_expectedSum S.A S.vals S.p.kTiles S.pre.kBound (fun j hj => by
    have := S.pre.kBound; simp [vals, show j < 16 by omega])

def oracle (S : FixedSetup) (c : ThreadCoord geometry) : Oracle :=
  if c.localThread.x.val = 0 then
    fun q => .scalar (.bits 32 (S.vals q))
  else
    fun q => if q = 0 then .scalar (.bits 32 1#32) else .scalar (.bits 32 (S.vals (q - 1)))

def steps (S : FixedSetup) (c : ThreadCoord geometry) : Nat :=
  if c.localThread.x.val = 0 then 18 + 9 * S.p.kTiles else consumerTotalSteps 0 S.p.kTiles

def exec (S : FixedSetup) : ExecutionCandidate (fixedKernel S.p S.profile S.initial) :=
  ⟨S.oracle, S.steps⟩

theorem exec_complete (S : FixedSetup) : S.exec.Complete := by
  intro c
  rcases threadCoord_cases c with rfl | rfl
  · exact (fixed_producer_forward S.p S.profile (S.oracle (coord tid0))
      S.pre.aNoWrap S.pre.aAligned S.pre.kPos S.pre.kBound S.vals
      (fun i _ => by simp [oracle, coord, tid0])).1
  · exact (fixed_consumer_forward_0 S.p S.profile (S.oracle (coord tid1))
      S.pre.outNoWrap S.pre.outAligned S.pre.disjoint S.pre.kPos S.pre.kBound
      1#32 (by decide) S.vals (by simp [oracle, coord, tid1])
      (fun j _ => by simp [oracle, coord, tid1])).1

theorem exec_events (S : FixedSetup) :
    S.exec.events =
      fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound ++
      fixedConsumerEvents S.p S.pre.outNoWrap S.pre.kBound 0 1#32 S.vals := by
  have hthreads : geometry.threadCoords = [coord tid0, coord tid1] := by decide
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
    ExecutionCandidate.finalState, fixedKernel, hthreads, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, exec, steps]
  have h0 := (fixed_producer_forward S.p S.profile (S.oracle (coord tid0))
    S.pre.aNoWrap S.pre.aAligned S.pre.kPos S.pre.kBound S.vals
    (fun i _ => by simp [oracle, coord, tid0])).2
  have h1 := (fixed_consumer_forward_0 S.p S.profile (S.oracle (coord tid1))
    S.pre.outNoWrap S.pre.outAligned S.pre.disjoint S.pre.kPos S.pre.kBound
    1#32 (by decide) S.vals (by simp [oracle, coord, tid1])
    (fun j _ => by simp [oracle, coord, tid1])).2
  change (MachineState.run fixedProgram geometry (coord tid0) S.profile (memory S.p)
      (S.oracle (coord tid0)) (18 + 9 * S.p.kTiles)).events ++
    (MachineState.run fixedProgram geometry (coord tid1) S.profile (memory S.p)
      (S.oracle (coord tid1)) (consumerTotalSteps 0 S.p.kTiles)).events = _
  rw [h0, h1]

def obs (S : FixedSetup) : ObservedExecution (fixedKernel S.p S.profile S.initial) where
  execution := S.exec
  domain := observationDomain S.p S.pre.aNoWrap S.pre.outNoWrap S.pre.disjoint
  observed := resultMemory S.initial (expectedSum S.A S.p.kTiles)

def uniqueWriter (S : FixedSetup) (byte : PhysicalByte) : Option Nat :=
  if byte.allocation = 3 ∧ byte.offset < 4 * S.p.kTiles then
    some (6 + 2 * (byte.offset / 4))
  else if byte.allocation = 3 ∧ 64 ≤ byte.offset ∧ byte.offset < 68 then
    some (5 + 2 * S.p.kTiles)
  else if byte.allocation = 2 ∧ byte.offset < 4 then
    some (12 + 3 * S.p.kTiles)
  else none

inductive PfxKind (K : Nat) : Nat → Type where
  | kStart : PfxKind K 0
  | pStart : PfxKind K 1
  | pParam0 : PfxKind K 2
  | pParam1 : PfxKind K 3
  | pParam2 : PfxKind K 4
  | pLoadA (i : Nat) (hi : i < K) : PfxKind K (5 + 2 * i)
  | pStoreS (i : Nat) (hi : i < K) : PfxKind K (6 + 2 * i)
  | pRel : PfxKind K (5 + 2 * K)
  | pExit : PfxKind K (6 + 2 * K)
  | cStart : PfxKind K (7 + 2 * K)
  | cParam0 : PfxKind K (8 + 2 * K)
  | cParam1 : PfxKind K (9 + 2 * K)
  | cParam2 : PfxKind K (10 + 2 * K)
  | cAcq : PfxKind K (11 + 2 * K)
  | cLoadS (j : Nat) (hj : j < K) : PfxKind K (12 + 2 * K + j)
  | cStoreOut : PfxKind K (12 + 3 * K)
  | cExit : PfxKind K (13 + 3 * K)
  | kEnd : PfxKind K (14 + 3 * K)

def classifyPfx (K id : Nat) (hid : id < 15 + 3 * K) : PfxKind K id :=
  if h0 : id = 0 then h0 ▸ .kStart
  else if h1 : id = 1 then h1 ▸ .pStart
  else if h2 : id = 2 then h2 ▸ .pParam0
  else if h3 : id = 3 then h3 ▸ .pParam1
  else if h4 : id = 4 then h4 ▸ .pParam2
  else if hL : id < 5 + 2 * K then
    if hev : (id - 5) % 2 = 0 then
      (show 5 + 2 * ((id - 5) / 2) = id by omega) ▸ .pLoadA ((id - 5) / 2) (by omega)
    else
      (show 6 + 2 * ((id - 5) / 2) = id by omega) ▸ .pStoreS ((id - 5) / 2) (by omega)
  else if h5 : id = 5 + 2 * K then h5 ▸ .pRel
  else if h6 : id = 6 + 2 * K then h6 ▸ .pExit
  else if h7 : id = 7 + 2 * K then h7 ▸ .cStart
  else if h8 : id = 8 + 2 * K then h8 ▸ .cParam0
  else if h9 : id = 9 + 2 * K then h9 ▸ .cParam1
  else if h10 : id = 10 + 2 * K then h10 ▸ .cParam2
  else if h11 : id = 11 + 2 * K then h11 ▸ .cAcq
  else if hC : id < 12 + 3 * K then
    (show 12 + 2 * K + (id - (12 + 2 * K)) = id by omega) ▸ .cLoadS (id - (12 + 2 * K)) (by omega)
  else if h12 : id = 12 + 3 * K then h12 ▸ .cStoreOut
  else if h13 : id = 13 + 3 * K then h13 ▸ .cExit
  else (show 14 + 3 * K = id by omega) ▸ .kEnd

def eventOfKind (S : FixedSetup) {id : Nat} : PfxKind S.p.kTiles id → Event SymbolicByte
  | .kStart => ⟨.boundary geometry.launch, .boundary .kernelStart⟩
  | .pStart => startEvent tid0
  | .pParam0 => param64Event S.p tid0 0 1
  | .pParam1 => param64Event S.p tid0 1 2
  | .pParam2 => param32Event S.p tid0 3
  | .pLoadA i hi => loadGlobalU32Event tid0 (S.p.aBase + 4 * i)
      (by have := S.pre.aNoWrap; have := S.pre.kBound; omega) (14 + 9 * i) (S.vals i)
  | .pStoreS i hi => storeSharedU32Event tid0 weakAttrs (4 * i)
      (by have := S.pre.kBound; omega) (17 + 9 * i) (S.vals i)
  | .pRel => storeSharedU32Event tid0 relAttrs 64 (by decide) (15 + 9 * S.p.kTiles) 1#32
  | .pExit => exitEvent tid0 (18 + 9 * S.p.kTiles)
  | .cStart => startEvent tid1
  | .cParam0 => param64Event S.p tid1 0 1
  | .cParam1 => param64Event S.p tid1 1 2
  | .cParam2 => param32Event S.p tid1 3
  | .cAcq => loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32
  | .cLoadS j hj => loadSharedU32Event tid1 weakAttrs (4 * j)
      (by have := S.pre.kBound; omega) (consumerTileInst 0 S.p.kTiles j) (S.vals j)
  | .cStoreOut => storeGlobalU32Event tid1 S.p.outBase S.pre.outNoWrap
      (consumerStoreInst 0 S.p.kTiles) (wordSum S.vals S.p.kTiles)
  | .cExit => exitEvent tid1 (consumerExitInst 0 S.p.kTiles)
  | .kEnd => ⟨.boundary geometry.launch, .boundary .kernelEnd⟩

private def kernelStartEv : Event SymbolicByte :=
  ⟨.boundary geometry.launch, .boundary .kernelStart⟩

private def kernelEndEv : Event SymbolicByte :=
  ⟨.boundary geometry.launch, .boundary .kernelEnd⟩

theorem obs_events_eq (S : FixedSetup) :
    S.obs.events =
      ([kernelStartEv] ++
        fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound ++
        fixedConsumerEvents S.p S.pre.outNoWrap S.pre.kBound 0 1#32 S.vals ++
        [kernelEndEv]) ++
      (observationSites S.p).map (fun site =>
        observerEvent geometry.launch site (resultMemory S.initial (expectedSum S.A S.p.kTiles) site.physical)) := by
  simp only [ObservedExecution.events, ObservedExecution.observerEvents, obs,
    observationDomain, kernelStartEv, kernelEndEv]
  rw [S.exec_events]
  simp only [fixedKernel, List.append_assoc]

theorem nonObs_getElem?_of_kind (S : FixedSetup) {id : Nat} (k : PfxKind S.p.kTiles id) :
    ([kernelStartEv] ++
      fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound ++
      fixedConsumerEvents S.p S.pre.outNoWrap S.pre.kBound 0 1#32 S.vals ++
      [kernelEndEv])[id]? = some (S.eventOfKind k) := by
  let K := S.p.kTiles
  have hpl := fixedProducerEvents_length S.p S.pre.aNoWrap S.vals S.pre.kBound
  have hcl := fixedConsumerEvents_length_0 S.p S.pre.outNoWrap S.pre.kBound 1#32 S.vals
  have hploop := producerLoopEvents_length S.p S.pre.aNoWrap S.vals K S.pre.kBound
  have hctile := consumerTileEvents_length 0 K K S.pre.kBound le_rfl S.vals
  have hlen1 : ([kernelStartEv] ++
      fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound ++
      fixedConsumerEvents S.p S.pre.outNoWrap S.pre.kBound 0 1#32 S.vals).length = 14 + 3 * K := by
    simp [hpl, hcl, K]; omega
  have hlen2 : ([kernelStartEv] ++
      fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound).length = 7 + 2 * K := by
    simp [hpl, K]; omega
  cases k with
  | kStart =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.getElem?_append_left (by simp)]
    rfl
  | pStart =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
    simp [fixedProducerEvents, eventOfKind]
  | pParam0 =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
    simp [fixedProducerEvents, eventOfKind]
  | pParam1 =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
    simp [fixedProducerEvents, eventOfKind]
  | pParam2 =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.getElem?_append_right (by simp)]
    simp [fixedProducerEvents, eventOfKind]
  | pLoadA i hi =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by simp only [List.length_singleton]; omega)]
    simp only [fixedProducerEvents, List.length_singleton]
    rw [List.getElem?_append_left (by simp [hploop, K]; omega),
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    have hm : 5 + 2 * i - 1 - 4 = 2 * i := by omega
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hm]
    rw [producerLoopEvents_getElem? S.p S.pre.aNoWrap S.vals K S.pre.kBound (2 * i) (by omega)]
    simp [show (2 * i) % 2 = 0 by omega, show (2 * i) / 2 = i by omega, eventOfKind]
  | pStoreS i hi =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by simp only [List.length_singleton]; omega)]
    simp only [fixedProducerEvents, List.length_singleton]
    rw [List.getElem?_append_left (by simp [hploop, K]; omega),
      List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    have hm : 6 + 2 * i - 1 - 4 = 2 * i + 1 := by omega
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hm]
    rw [producerLoopEvents_getElem? S.p S.pre.aNoWrap S.vals K S.pre.kBound (2 * i + 1) (by omega)]
    simp [show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, eventOfKind]
  | pRel =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by simp only [List.length_singleton]; omega)]
    simp only [fixedProducerEvents, List.length_singleton]
    rw [List.getElem?_append_right (by simp [hploop, K]; omega)]
    have hm : 5 + 2 * S.p.kTiles - 1 - ([startEvent tid0, param64Event S.p tid0 0 1,
        param64Event S.p tid0 1 2, param32Event S.p tid0 3] ++
        producerLoopEvents S.p S.pre.aNoWrap S.vals S.p.kTiles S.pre.kBound).length = 0 := by
      simp [hploop, K]; omega
    rw [hm]; rfl
  | pExit =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
      List.getElem?_append_right (by simp only [List.length_singleton]; omega)]
    simp only [fixedProducerEvents, List.length_singleton]
    rw [List.getElem?_append_right (by simp [hploop, K]; omega)]
    have hm : 6 + 2 * S.p.kTiles - 1 - ([startEvent tid0, param64Event S.p tid0 0 1,
        param64Event S.p tid0 1 2, param32Event S.p tid0 3] ++
        producerLoopEvents S.p S.pre.aNoWrap S.vals S.p.kTiles S.pre.kBound).length = 1 := by
      simp [hploop, K]; omega
    rw [hm]; rfl
  | cStart =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    simp [fixedConsumerEvents, spinZeroEvents, eventOfKind, K]
  | cParam0 =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    have hm : 8 + 2 * S.p.kTiles - (7 + 2 * K) = 1 := by omega
    rw [hm]; simp [fixedConsumerEvents, spinZeroEvents, eventOfKind]
  | cParam1 =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    have hm : 9 + 2 * S.p.kTiles - (7 + 2 * K) = 2 := by omega
    rw [hm]; simp [fixedConsumerEvents, spinZeroEvents, eventOfKind]
  | cParam2 =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    have hm : 10 + 2 * S.p.kTiles - (7 + 2 * K) = 3 := by omega
    rw [hm]; simp [fixedConsumerEvents, spinZeroEvents, eventOfKind]
  | cAcq =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    have hm : 11 + 2 * S.p.kTiles - (7 + 2 * K) = 4 := by omega
    rw [hm]; simp [fixedConsumerEvents, spinZeroEvents, eventOfKind]
  | cLoadS j hj =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    simp only [fixedConsumerEvents, spinZeroEvents, List.append_nil]
    rw [List.getElem?_append_left (by simp [hctile, K]; omega),
      List.getElem?_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    have hm : 12 + 2 * S.p.kTiles + j - (7 + 2 * K) -
        ([startEvent tid1, param64Event S.p tid1 0 1, param64Event S.p tid1 1 2, param32Event S.p tid1 3] ++
         [loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32]).length = j := by simp [K]; omega
    rw [hm]
    exact consumerTileEvents_getElem? 0 S.p.kTiles S.p.kTiles S.pre.kBound le_rfl S.vals j hj
  | cStoreOut =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    simp only [fixedConsumerEvents, spinZeroEvents, List.append_nil]
    rw [List.getElem?_append_right (by simp [hctile, K]; omega)]
    have hm : 12 + 3 * S.p.kTiles - (7 + 2 * K) -
        ([startEvent tid1, param64Event S.p tid1 0 1, param64Event S.p tid1 1 2, param32Event S.p tid1 3] ++
         [loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32] ++
         consumerTileEvents 0 S.p.kTiles S.pre.kBound S.vals S.p.kTiles le_rfl).length = 0 := by
      simp [hctile, K]; omega
    rw [hm]; rfl
  | cExit =>
    rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega), hlen2]
    simp only [fixedConsumerEvents, spinZeroEvents, List.append_nil]
    rw [List.getElem?_append_right (by simp [hctile, K]; omega)]
    have hm : 13 + 3 * S.p.kTiles - (7 + 2 * K) -
        ([startEvent tid1, param64Event S.p tid1 0 1, param64Event S.p tid1 1 2, param32Event S.p tid1 3] ++
         [loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32] ++
         consumerTileEvents 0 S.p.kTiles S.pre.kBound S.vals S.p.kTiles le_rfl).length = 1 := by
      simp [hctile, K]; omega
    rw [hm]; rfl
  | kEnd =>
    rw [List.getElem?_append_right (by omega), hlen1]
    simp [K, eventOfKind, kernelEndEv]

theorem graph_event?_eq (S : FixedSetup) (w : ConsistencyWitness) (id : Nat) :
    (w.graph (.single S.obs)).event? id =
      if h1 : id < 15 + 3 * S.p.kTiles then some (S.eventOfKind (classifyPfx S.p.kTiles id h1))
      else if id < 15 + 3 * S.p.kTiles + 68 then
        let site := obsSiteAt S.p (id - (15 + 3 * S.p.kTiles))
        some (observerEvent geometry.launch site
          (resultMemory S.initial (expectedSum S.A S.p.kTiles) site.physical))
      else none := by
  change S.obs.events[id]? = _
  rw [S.obs_events_eq, List.getElem?_append]
  have hlen : ([kernelStartEv] ++
      fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound ++
      fixedConsumerEvents S.p S.pre.outNoWrap S.pre.kBound 0 1#32 S.vals ++
      [kernelEndEv]).length = 15 + 3 * S.p.kTiles := by
    simp [fixedProducerEvents_length, fixedConsumerEvents_length_0]; omega
  rw [hlen]
  by_cases h1 : id < 15 + 3 * S.p.kTiles
  · simp only [h1, ↓reduceIte, ↓reduceDIte]
    exact S.nonObs_getElem?_of_kind (classifyPfx S.p.kTiles id h1)
  · simp only [h1, ↓reduceIte, ↓reduceDIte, List.getElem?_map]
    by_cases h2 : id < 15 + 3 * S.p.kTiles + 68
    · simp only [h2, ↓reduceIte]
      rw [observationSites_getElem? S.p (id - (15 + 3 * S.p.kTiles)) (by omega)]
      rfl
    · simp only [h2, ↓reduceIte]
      have hge : (observationSites S.p).length ≤ id - (15 + 3 * S.p.kTiles) := by
        rw [observationSites_length]; omega
      rw [List.getElem?_eq_none hge]; rfl

theorem graph_event?_cases (S : FixedSetup) (w : ConsistencyWitness)
    {id : Nat} {ev : Event SymbolicByte}
    (hev : (w.graph (.single S.obs)).event? id = some ev) :
    (∃ (k : PfxKind S.p.kTiles id), ev = S.eventOfKind k) ∨
    (15 + 3 * S.p.kTiles ≤ id ∧ id < 15 + 3 * S.p.kTiles + 68 ∧
      let site := obsSiteAt S.p (id - (15 + 3 * S.p.kTiles))
      ev = observerEvent geometry.launch site
        (resultMemory S.initial (expectedSum S.A S.p.kTiles) site.physical)) := by
  rw [S.graph_event?_eq] at hev
  by_cases h1 : id < 15 + 3 * S.p.kTiles
  · simp only [h1, ↓reduceDIte] at hev
    exact Or.inl ⟨classifyPfx S.p.kTiles id h1, (Option.some.inj hev).symm⟩
  · simp only [h1, ↓reduceDIte] at hev
    by_cases h2 : id < 15 + 3 * S.p.kTiles + 68
    · simp only [h2, ↓reduceIte] at hev
      exact Or.inr ⟨by omega, h2, (Option.some.inj hev).symm⟩
    · simp only [h2, ↓reduceIte] at hev
      cases hev

theorem graph_event?_of_kind (S : FixedSetup) (w : ConsistencyWitness) {id : Nat}
    (k : PfxKind S.p.kTiles id) :
    (w.graph (.single S.obs)).event? id = some (S.eventOfKind k) := by
  change S.obs.events[id]? = _
  rw [S.obs_events_eq, List.getElem?_append_left]
  · exact S.nonObs_getElem?_of_kind k
  · have hlen : ([kernelStartEv] ++
        fixedProducerEvents S.p S.pre.aNoWrap S.vals S.pre.kBound ++
        fixedConsumerEvents S.p S.pre.outNoWrap S.pre.kBound 0 1#32 S.vals ++
        [kernelEndEv]).length = 15 + 3 * S.p.kTiles := by
      simp [fixedProducerEvents_length, fixedConsumerEvents_length_0]; omega
    rw [hlen]; cases k <;> omega

noncomputable def witness (S : FixedSetup) : ConsistencyWitness :=
  let base := S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
  { rf := fun byte src rd =>
      base.toByteGraph.readsByte rd byte ∧
      src = match S.uniqueWriter byte with | none => .initial | some wid => .event wid
    co := uniqueWriterCO S.uniqueWriter
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := ExecutionGraph.emptyMBarrierMatching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

private def prodInst (K id : Nat) : Nat :=
  if id = 1 then 0 else if id = 2 then 1 else if id = 3 then 2 else if id = 4 then 3
  else if id < 5 + 2 * K then
    (if (id - 5) % 2 = 0 then 14 + 9 * ((id - 5) / 2) else 17 + 9 * ((id - 5) / 2))
  else if id = 5 + 2 * K then 15 + 9 * K else 18 + 9 * K

private def consInst (K id : Nat) : Nat :=
  if id = 7 + 2 * K then 0 else if id = 8 + 2 * K then 1
  else if id = 9 + 2 * K then 2 else if id = 10 + 2 * K then 3
  else if id = 11 + 2 * K then 12
  else if id < 12 + 3 * K then consumerTileInst 0 K (id - (12 + 2 * K))
  else if id = 12 + 3 * K then consumerStoreInst 0 K else consumerExitInst 0 K

private theorem prodInst_strictMono (K a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 6 + 2 * K) :
    prodInst K a < prodInst K b := by
  unfold prodInst
  split_ifs <;> omega

private theorem consInst_strictMono (K a b : Nat) (hK1 : 1 ≤ K)
    (ha : 7 + 2 * K ≤ a) (hab : a < b) (hb : b ≤ 13 + 3 * K) :
    consInst K a < consInst K b := by
  unfold consInst
  split_ifs
  all_goals
    first
    | omega
    | (have := consumerTileInst_gt_acq 0 K (b - (12 + 2 * K)); omega)
    | (have := consumerTileInst_strictMono 0 K (a - (12 + 2 * K)) (b - (12 + 2 * K)) (by omega) (by omega); omega)
    | (have := consumerTileInst_lt_store 0 K (a - (12 + 2 * K)) hK1 (by omega);
       simp only [consumerExitInst, consumerStoreInst] at *; omega)
    | (simp only [consumerExitInst, consumerStoreInst, consumerStoreStep]; split_ifs <;> omega)

theorem kind_programPoint_info (S : FixedSetup) {id : Nat} (k : PfxKind S.p.kTiles id)
    (pt : ProgramPoint) (hp : (S.eventOfKind k).programPoint = some pt) :
    pt.slot = 0 ∧ pt.phase = 0 ∧
    ((pt.thread = thread tid0 ∧ 1 ≤ id ∧ id ≤ 6 + 2 * S.p.kTiles ∧ pt.instruction = prodInst S.p.kTiles id) ∨
     (pt.thread = thread tid1 ∧ 7 + 2 * S.p.kTiles ≤ id ∧ id ≤ 13 + 3 * S.p.kTiles ∧ pt.instruction = consInst S.p.kTiles id)) := by
  have hK1 := S.pre.kPos
  cases k with
  | kStart | kEnd => simp [eventOfKind, Event.programPoint, EventOrigin.programPoint] at hp
  | pStart | pParam0 | pParam1 | pParam2 | pRel | pExit =>
    simp [eventOfKind, startEvent, param64Event, param32Event, storeSharedU32Event, exitEvent,
      Event.programPoint, EventOrigin.programPoint] at hp
    subst hp; refine ⟨rfl, rfl, Or.inl ⟨rfl, by omega, by omega, ?_⟩⟩
    dsimp only; unfold prodInst; split_ifs <;> omega
  | pLoadA i hi =>
    simp [eventOfKind, loadGlobalU32Event, Event.programPoint, EventOrigin.programPoint] at hp
    subst hp; refine ⟨rfl, rfl, Or.inl ⟨rfl, by omega, by omega, ?_⟩⟩
    dsimp only; unfold prodInst; split_ifs <;> omega
  | pStoreS i hi =>
    simp [eventOfKind, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint] at hp
    subst hp; refine ⟨rfl, rfl, Or.inl ⟨rfl, by omega, by omega, ?_⟩⟩
    dsimp only; unfold prodInst; split_ifs <;> omega
  | cStart | cParam0 | cParam1 | cParam2 | cAcq | cStoreOut | cExit =>
    simp [eventOfKind, startEvent, param64Event, param32Event, loadSharedU32Event,
      storeGlobalU32Event, exitEvent, Event.programPoint, EventOrigin.programPoint] at hp
    subst hp; refine ⟨rfl, rfl, Or.inr ⟨rfl, by omega, by omega, ?_⟩⟩
    dsimp only; unfold consInst; split_ifs <;> omega
  | cLoadS j hj =>
    simp [eventOfKind, loadSharedU32Event, Event.programPoint, EventOrigin.programPoint] at hp
    subst hp; refine ⟨rfl, rfl, Or.inr ⟨rfl, by omega, by omega, ?_⟩⟩
    dsimp only; unfold consInst; split_ifs <;> try omega
    congr 1; omega

private theorem plain_events (S : FixedSetup) : (S.witness.graph (.single S.obs)).PlainEvents := by
  intro id ev hev
  rcases S.graph_event?_cases S.witness hev with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
  · cases k <;>
      simp [eventOfKind, PlainEvent, startEvent, param64Event, param32Event, loadGlobalU32Event,
        storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent,
        weakAttrs, relAttrs, acqAttrs]
  · simp [PlainEvent, observerEvent]

private theorem no_rmw (S : FixedSetup) (id : Nat) :
    ¬ (S.witness.graph (.single S.obs)).toByteGraph.rmw id := by
  rintro ⟨op, hop, hrmw⟩
  cases he : (S.witness.graph (.single S.obs)).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.graph_event?_cases S.witness he with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
    · cases k <;>
        simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
          storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent, Event.memory?] at hm <;>
        (subst hm; simp [MemoryOperation.isRMW] at hrmw)
    · simp [observerEvent, Event.memory?] at hm; subst hm; simp [MemoryOperation.isRMW] at hrmw

private theorem event_ownership (S : FixedSetup) :
    (S.witness.graph (.single S.obs)).eventOwnership := by
  intro id ev hev
  rcases S.graph_event?_cases S.witness hev with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
  · cases k <;>
      simp [eventOfKind, Event.ownershipOK, Event.memory?, EventOrigin.participant,
        startEvent, param64Event, param32Event, loadGlobalU32Event,
        storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

private theorem pt_info (S : FixedSetup) (id : Nat) (pt : ProgramPoint)
    (hp : (S.witness.graph (.single S.obs)).programPoint id = some pt) :
    pt.slot = 0 ∧ pt.phase = 0 ∧
    ((pt.thread = thread tid0 ∧ 1 ≤ id ∧ id ≤ 6 + 2 * S.p.kTiles ∧ pt.instruction = prodInst S.p.kTiles id) ∨
     (pt.thread = thread tid1 ∧ 7 + 2 * S.p.kTiles ≤ id ∧ id ≤ 13 + 3 * S.p.kTiles ∧ pt.instruction = consInst S.p.kTiles id)) := by
  cases he : (S.witness.graph (.single S.obs)).event? id with
  | none => simp [ExecutionGraph.programPoint, he] at hp
  | some ev =>
    have hp' : ev.programPoint = some pt := by simpa [ExecutionGraph.programPoint, he] using hp
    rcases S.graph_event?_cases S.witness he with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
    · exact S.kind_programPoint_info k pt hp'
    · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hp'

private theorem pp_unique (S : FixedSetup) :
    (S.witness.graph (.single S.obs)).uniqueProgramPoints := by
  have hne01 : thread tid0 ≠ thread tid1 := fun h => by have := thread_injective h; simp [tid0, tid1] at this
  intro id1 id2 pt hp1 hp2
  obtain ⟨_, _, h1⟩ := S.pt_info id1 pt hp1
  obtain ⟨_, _, h2⟩ := S.pt_info id2 pt hp2
  rcases h1 with ⟨ht1, ha1, hb1, hi1⟩ | ⟨ht1, ha1, hb1, hi1⟩ <;>
  rcases h2 with ⟨ht2, ha2, hb2, hi2⟩ | ⟨ht2, ha2, hb2, hi2⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := prodInst_strictMono S.p.kTiles id1 id2 ha1 hlt hb2; rw [← hi1, ← hi2] at this; omega
    · have := prodInst_strictMono S.p.kTiles id2 id1 ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega
  · exact False.elim (hne01 (ht1.symm.trans ht2))
  · exact False.elim (hne01 (ht2.symm.trans ht1))
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := consInst_strictMono S.p.kTiles id1 id2 S.pre.kPos ha1 hlt hb2; rw [← hi1, ← hi2] at this; omega
    · have := consInst_strictMono S.p.kTiles id2 id1 S.pre.kPos ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega

private theorem po_forward (S : FixedSetup) (x y : Nat)
    (h : (S.witness.graph (.single S.obs)).po x y) : x < y := by
  have hne01 : thread tid0 ≠ thread tid1 := fun h => by have := thread_injective h; simp [tid0, tid1] at this
  obtain ⟨pt1, pt2, hp1, hp2, hth, hord⟩ := h
  obtain ⟨hs1, hph1, h1⟩ := S.pt_info x pt1 hp1
  obtain ⟨hs2, hph2, h2⟩ := S.pt_info y pt2 hp2
  have hlt_inst : pt1.instruction < pt2.instruction := by
    rcases hord with hlt | ⟨_, hlt⟩
    · exact hlt
    · omega
  rcases h1 with ⟨ht1, ha1, hb1, hi1⟩ | ⟨ht1, ha1, hb1, hi1⟩ <;>
  rcases h2 with ⟨ht2, ha2, hb2, hi2⟩ | ⟨ht2, ha2, hb2, hi2⟩
  · by_contra hge
    have hle : y ≤ x := by omega
    rcases Nat.lt_or_eq_of_le hle with hgt | rfl
    · have := prodInst_strictMono S.p.kTiles y x ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega
    · rw [hi1, hi2] at hlt_inst; omega
  · exact False.elim (hne01 (ht1.symm.trans (hth.trans ht2)))
  · exact False.elim (hne01 (ht2.symm.trans (hth.symm.trans ht1)))
  · by_contra hge
    have hle : y ≤ x := by omega
    rcases Nat.lt_or_eq_of_le hle with hgt | rfl
    · have := consInst_strictMono S.p.kTiles y x S.pre.kPos ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega
    · rw [hi1, hi2] at hlt_inst; omega

private theorem comp_forward (S : FixedSetup) (x y : Nat)
    (hc : (S.witness.graph (.single S.obs)).completionSW x y) : x < y := by
  let K := S.p.kTiles
  rcases hc with ⟨a, b, _, _, hx, hy, _, hka, _, hkb, _⟩ |
      ⟨a, b, _, _, hx, hy, _, hka, hob, _⟩ |
      ⟨a, b, _, _, hx, hy, _, hka, _, hkb, _⟩ |
      ⟨a, _, _, _, _, _, _, hx, _, hoa, _, _, _⟩
  · have hxb : x < 14 + 3 * K := by
      rcases S.graph_event?_cases S.witness hx with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
      · cases k <;>
          simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
            storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hka <;> omega
      · simp [observerEvent] at hka
    have hyb : y = 14 + 3 * K := by
      rcases S.graph_event?_cases S.witness hy with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
      · cases k <;>
          simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
            storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hkb
        omega
      · simp [observerEvent] at hkb
    omega
  · have hxb : x = 14 + 3 * K := by
      rcases S.graph_event?_cases S.witness hx with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
      · cases k <;>
          simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
            storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hka
        omega
      · simp [observerEvent] at hka
    have hyb : 15 + 3 * K ≤ y := by
      rcases S.graph_event?_cases S.witness hy with ⟨k, rfl⟩ | ⟨hlo, _, rfl⟩
      · cases k <;>
          simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
            storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hob
      · exact hlo
    omega
  · have hxb : x = 0 := by
      rcases S.graph_event?_cases S.witness hx with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
      · cases k <;>
          simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
            storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hka
        omega
      · simp [observerEvent] at hka
    have hyb : 1 ≤ y := by
      rcases S.graph_event?_cases S.witness hy with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
      · cases k <;>
          simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
            storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hkb <;> omega
      · simp [observerEvent] at hkb
    omega
  · rcases S.graph_event?_cases S.witness hx with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
    · cases k <;>
        simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
          storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent] at hoa
    · simp [observerEvent] at hoa

private theorem unique_write (S : FixedSetup) (wid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.witness.graph (.single S.obs)).toByteGraph.writes wid byte v) :
    S.uniqueWriter byte = some wid := by
  have hK15 := S.pre.kBound
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases he : (S.witness.graph (.single S.obs)).event? wid with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.graph_event?_cases S.witness he with ⟨k, rfl⟩ | ⟨_, _, rfl⟩
    · cases k with
      | pStoreS i hi =>
        simp [eventOfKind, storeSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
        have hph' : (sharedU32Access (4 * i) _ (S.vals i)).atPhysical (memory S.p).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, _⟩ := hph'
        have hb := b.isLt
        simp [uniqueWriter, show 4 * i + b.val < 4 * S.p.kTiles by omega,
          show (4 * i + b.val) / 4 = i by omega]
      | pRel =>
        simp [eventOfKind, storeSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
        have hph' : (sharedU32Access 64 (by decide) 1#32).atPhysical (memory S.p).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, _⟩ := hph'
        have hb := b.isLt
        simp [uniqueWriter, show ¬ (64 + b.val < 4 * S.p.kTiles) by omega,
          show 64 ≤ 64 + b.val by omega, show 64 + b.val < 68 by omega]
      | cStoreOut =>
        simp [eventOfKind, storeGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
        have hph' : (globalU32Access S.p.outBase S.pre.outNoWrap (wordSum S.vals S.p.kTiles)).atPhysical
            (memory S.p).layout byte v := hph
        rw [globalOut_atPhysical_iff S.p S.pre.outNoWrap S.pre.disjoint] at hph'
        obtain ⟨b, rfl, _⟩ := hph'
        simp [uniqueWriter, b.isLt]
      | _ =>
        simp [eventOfKind, startEvent, param64Event, param32Event, loadGlobalU32Event,
          loadSharedU32Event, exitEvent, Event.memory?] at hm
        try (subst hm; cases hwr)
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem writer_exists (S : FixedSetup) (byte : PhysicalByte) (wid : Nat)
    (hu : S.uniqueWriter byte = some wid) :
    ∃ v, (S.witness.graph (.single S.obs)).toByteGraph.writes wid byte v := by
  have hK15 := S.pre.kBound
  rcases byte with ⟨a, o⟩
  unfold uniqueWriter at hu
  dsimp only at hu
  split_ifs at hu with h1 h2 h3
  · injection hu with hw; subst hw
    set i := o / 4
    let b : Fin 4 := ⟨o % 4, Nat.mod_lt _ (by decide)⟩
    have he := S.graph_event?_of_kind S.witness (.pStoreS i (by omega))
    refine ⟨integerBytes 4 (S.vals i) b, _,
      by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, eventOfKind,
        storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (sharedU32Access (4 * i) _ (S.vals i)).atPhysical (memory S.p).layout ⟨a, o⟩ _
    rw [shared_atPhysical_iff]
    exact ⟨b, by dsimp only [b]; congr 1; exact h1.1; omega, rfl⟩
  · injection hu with hw; subst hw
    let b : Fin 4 := ⟨o - 64, by omega⟩
    have he := S.graph_event?_of_kind S.witness .pRel
    refine ⟨integerBytes 4 1#32 b, _,
      by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, eventOfKind,
        storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (sharedU32Access 64 (by decide) 1#32).atPhysical (memory S.p).layout ⟨a, o⟩ _
    rw [shared_atPhysical_iff]
    exact ⟨b, by dsimp only [b]; congr 1; exact h2.1; omega, rfl⟩
  · injection hu with hw; subst hw
    let b : Fin 4 := ⟨o, h3.2⟩
    have he := S.graph_event?_of_kind S.witness .cStoreOut
    refine ⟨integerBytes 4 (wordSum S.vals S.p.kTiles) b, _,
      by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, eventOfKind,
        storeGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (globalU32Access S.p.outBase S.pre.outNoWrap _).atPhysical (memory S.p).layout ⟨a, o⟩ _
    rw [globalOut_atPhysical_iff S.p S.pre.outNoWrap S.pre.disjoint]
    exact ⟨b, by dsimp only [b]; congr 1; exact h3.1, rfl⟩

private theorem read_info (S : FixedSetup) (rd : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : (S.witness.graph (.single S.obs)).toByteGraph.reads rd byte v) :
    (∀ wid, S.uniqueWriter byte = some wid → wid < rd) ∧
    (S.witness.graph (.single S.obs)).toByteGraph.sourceValue byte
      (match S.uniqueWriter byte with | none => .initial | some wid => .event wid) v := by
  let g := S.witness.graph (.single S.obs)
  have hK15 := S.pre.kBound
  obtain ⟨op, hop, acc, hrd, hph⟩ := hr
  cases he : g.event? rd with
  | none => simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.graph_event?_cases S.witness he with ⟨k, rfl⟩ | ⟨hlo, hhi, rfl⟩
    · cases k with
      | pParam0 | cParam0 =>
        simp [eventOfKind, param64Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param64Access S.p 0).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : S.uniqueWriter ⟨0, 8 * (0 : Fin 2).val + b.val⟩ = none := by simp [uniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change S.initial ⟨0, _⟩ = _
        simpa [parameterByte, param64Value, b.isLt] using S.pre.parameterBytes ⟨b.val, by have := b.isLt; omega⟩
      | pParam1 | cParam1 =>
        simp [eventOfKind, param64Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param64Access S.p 1).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : S.uniqueWriter ⟨0, 8 * (1 : Fin 2).val + b.val⟩ = none := by simp [uniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change S.initial ⟨0, _⟩ = _
        have h := S.pre.parameterBytes ⟨8 + b.val, by have := b.isLt; omega⟩
        simpa [parameterByte, param64Value, show ¬ (8 + b.val < 8) by omega,
          show 8 + b.val < 16 by have := b.isLt; omega] using h
      | pParam2 | cParam2 =>
        simp [eventOfKind, param32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param32Access S.p).atPhysical (memory S.p).layout byte v := hph
        rw [param32_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : S.uniqueWriter ⟨0, 16 + b.val⟩ = none := by simp [uniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change S.initial ⟨0, _⟩ = _
        have h := S.pre.parameterBytes ⟨16 + b.val, by have := b.isLt; omega⟩
        simpa [parameterByte, show ¬ (16 + b.val < 8) by omega, show ¬ (16 + b.val < 16) by omega] using h
      | pLoadA i hi =>
        simp [eventOfKind, loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (globalU32Access (S.p.aBase + 4 * i) _ (S.vals i)).atPhysical (memory S.p).layout byte v := hph
        rw [globalA_atPhysical_iff S.p S.pre.aNoWrap i (by omega)] at hph'
        obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : S.uniqueWriter ⟨1, 4 * i + b.val⟩ = none := by simp [uniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change S.initial ⟨1, _⟩ = _
        simpa [vals, show i < 16 by omega] using S.pre.inputA ⟨i, by omega⟩ b
      | cAcq =>
        simp [eventOfKind, loadSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (sharedU32Access 64 (by decide) 1#32).atPhysical (memory S.p).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hb := b.isLt
        have hu : S.uniqueWriter ⟨3, 64 + b.val⟩ = some (5 + 2 * S.p.kTiles) := by
          simp [uniqueWriter, show ¬ (64 + b.val < 4 * S.p.kTiles) by omega,
            show 64 ≤ 64 + b.val by omega, show 64 + b.val < 68 by omega]
        rw [hu]; refine ⟨fun wid h => by cases h; omega, ?_⟩
        change g.toByteGraph.writes (5 + 2 * S.p.kTiles) ⟨3, 64 + b.val⟩ (integerBytes 4 1#32 b)
        have hw := S.graph_event?_of_kind S.witness .pRel
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw,
          eventOfKind, storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
        change (sharedU32Access 64 (by decide) 1#32).atPhysical (memory S.p).layout _ _
        rw [shared_atPhysical_iff]; exact ⟨b, rfl, rfl⟩
      | cLoadS j hj =>
        simp [eventOfKind, loadSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (sharedU32Access (4 * j) _ (S.vals j)).atPhysical (memory S.p).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hb := b.isLt
        have hu : S.uniqueWriter ⟨3, 4 * j + b.val⟩ = some (6 + 2 * j) := by
          simp [uniqueWriter, show 4 * j + b.val < 4 * S.p.kTiles by omega,
            show (4 * j + b.val) / 4 = j by omega]
        rw [hu]; refine ⟨fun wid h => by cases h; omega, ?_⟩
        change g.toByteGraph.writes (6 + 2 * j) ⟨3, 4 * j + b.val⟩ (integerBytes 4 (S.vals j) b)
        have hw := S.graph_event?_of_kind S.witness (.pStoreS j hj)
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw,
          eventOfKind, storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
        change (sharedU32Access (4 * j) _ (S.vals j)).atPhysical (memory S.p).layout _ _
        rw [shared_atPhysical_iff]; exact ⟨b, rfl, rfl⟩
      | _ =>
        simp [eventOfKind, startEvent, storeSharedU32Event, storeGlobalU32Event, exitEvent, Event.memory?] at hm
        try (subst hm; cases hrd)
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hrd
      let k := rd - (15 + 3 * S.p.kTiles)
      by_cases h64 : k < 64
      · have hsite : obsSiteAt S.p k = ⟨⟨.global 0, BitVec.ofNat 64 (S.p.aBase + k)⟩, ⟨1, k⟩⟩ := by
          simp [obsSiteAt, h64]
        rw [hsite] at hph
        obtain ⟨hsp, hv⟩ := observer_access_physical_unique (memory S.p).layout
          ⟨⟨.global 0, BitVec.ofNat 64 (S.p.aBase + k)⟩, ⟨1, k⟩⟩ _ byte v
          (memory_global_a S.p S.pre.aNoWrap k h64) hph
        subst hsp; subst hv
        have hu : S.uniqueWriter ⟨1, k⟩ = none := by simp [uniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change S.initial ⟨1, k⟩ = resultMemory S.initial (expectedSum S.A S.p.kTiles) ⟨1, k⟩
        simp [resultMemory]
      · have hlt4 : k - 64 < 4 := by omega
        have hsite : obsSiteAt S.p k = ⟨⟨.global 0, BitVec.ofNat 64 (S.p.outBase + (k - 64))⟩, ⟨2, k - 64⟩⟩ := by
          simp [obsSiteAt, h64]
        rw [hsite] at hph
        obtain ⟨hsp, hv⟩ := observer_access_physical_unique (memory S.p).layout
          ⟨⟨.global 0, BitVec.ofNat 64 (S.p.outBase + (k - 64))⟩, ⟨2, k - 64⟩⟩ _ byte v
          (memory_global_out S.p S.pre.outNoWrap S.pre.disjoint (k - 64) hlt4) hph
        subst hsp; subst hv
        have hu : S.uniqueWriter ⟨2, k - 64⟩ = some (12 + 3 * S.p.kTiles) := by
          simp [uniqueWriter, hlt4]
        rw [hu]; refine ⟨fun wid h => by cases h; omega, ?_⟩
        change g.toByteGraph.writes (12 + 3 * S.p.kTiles) ⟨2, k - 64⟩
          (resultMemory S.initial (expectedSum S.A S.p.kTiles) ⟨2, k - 64⟩)
        have hw := S.graph_event?_of_kind S.witness .cStoreOut
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw,
          eventOfKind, storeGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
        change (globalU32Access S.p.outBase S.pre.outNoWrap (wordSum S.vals S.p.kTiles)).atPhysical
          (memory S.p).layout ⟨2, k - 64⟩ _
        rw [globalOut_atPhysical_iff S.p S.pre.outNoWrap S.pre.disjoint]
        refine ⟨⟨k - 64, hlt4⟩, rfl, ?_⟩
        simp [resultMemory, hlt4, S.wordSum_vals]

theorem candidate_constraints (S : FixedSetup) : CandidateConstraints (.single S.obs) S.witness := by
  have hno_sc : ∀ id ev, (S.witness.graph (.single S.obs)).event? id = some ev → ¬ ev.scFence := by
    intro id ev hev; have hp := S.plain_events id ev hev
    rcases ev with ⟨_, ek⟩; cases ek <;> simp [PlainEvent, Event.scFence] at hp ⊢
  exact build_unique_writer_constraints S.obs S.uniqueWriter S.witness S.exec_complete
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ h => h) rfl
    S.plain_events hno_sc S.no_rmw S.event_ownership S.pp_unique S.po_forward S.comp_forward
    S.unique_write S.writer_exists
    (fun byte wid rd hu ⟨v, hr⟩ => (S.read_info rd byte v hr).1 wid hu)
    (fun rd byte v hr => (S.read_info rd byte v hr).2)

end FixedSetup

/-- Joint non-vacuity for `fixedKernel` (`BUG-0018`, CUTLASS PR #2275):
for every valid layout with `1 ≤ kTiles ≤ 15`, arbitrary inputs `A : Fin 16 → Word32`,
and arbitrary `MachineProfile`, there exists a `Consistent`, `Complete` execution with
cross-thread release/acquire synchronization. -/
theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory) (A : Fin 16 → Word32)
    (hpre : Pre p initial A) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      Consistent e ∧ e.execution.Complete := by
  let S : FixedSetup := ⟨p, profile, initial, A, hpre⟩
  exact ⟨S.obs, ⟨fixed_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩, S.exec_complete⟩

end Cutlass.Bug0018PipelineTail
