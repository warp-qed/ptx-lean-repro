import cutlass.Bug0024RmsNormOffset.SourceProof
import cutlass.Bug0024RmsNormOffset.WitnessBase

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model
set_option maxHeartbeats 400000

private def ctaOf (t : Fin 4) : Cta := ⟨t.val / 2, by have := t.isLt; omega⟩
private def laneOf (t : Fin 4) : Lane := ⟨t.val % 2, by have := t.isLt; omega⟩
private def wOtherLane (l : Lane) : Lane := ⟨1 - l.val, by have := l.isLt; omega⟩

private theorem wThread_inj {t1 t2 : Fin 4}
    (h : thread (ctaOf t1) (laneOf t1) = thread (ctaOf t2) (laneOf t2)) : t1 = t2 := by
  fin_cases t1 <;> fin_cases t2 <;>
    simp [thread, geometry, coord, ctaOf, laneOf, LaunchGeometry.threadId, Coord3.linear] at h ⊢

private def witnessOracle (v p : ℝ) : Oracle :=
  fun q => if q = 0 then .scalar (.real .f32 v) else .scalar (.real .f32 p)

private noncomputable def fixedObsMem (initial : InitialMemory) (x : Cta → Lane → ℝ) : InitialMemory :=
  fun byte =>
    if h2 : byte.allocation = 2 ∧ byte.offset < 8 then
      let l : Lane := ⟨byte.offset / 4, by omega⟩
      let i : Fin 4 := ⟨byte.offset % 4, by omega⟩
      realBytes .f32 (threadOutput (x ⟨0, by decide⟩ l)
        (x ⟨0, by decide⟩ (wOtherLane l) * x ⟨0, by decide⟩ (wOtherLane l))) i
    else if h3 : byte.allocation = 3 ∧ byte.offset < 8 then
      let l : Lane := ⟨byte.offset / 4, by omega⟩
      let i : Fin 4 := ⟨byte.offset % 4, by omega⟩
      realBytes .f32 (threadOutput (x ⟨1, by decide⟩ l)
        (x ⟨1, by decide⟩ (wOtherLane l) * x ⟨1, by decide⟩ (wOtherLane l))) i
    else initial byte

private noncomputable def buggyObsMem (initial : InitialMemory) : InitialMemory :=
  fun byte =>
    if h2 : byte.allocation = 2 ∧ byte.offset < 8 then
      let i : Fin 4 := ⟨byte.offset % 4, by omega⟩
      realBytes .f32 (threadOutput 0 (0 * 0)) i
    else initial byte

private def selectedSource (isBuggy : Bool) (byte : PhysicalByte) : WriteSource :=
  if byte.allocation = 2 ∧ byte.offset < 4 then
    if isBuggy then .event 26 else .event 8
  else if byte.allocation = 2 ∧ 4 ≤ byte.offset ∧ byte.offset < 8 then
    if isBuggy then .event 35 else .event 17
  else if !isBuggy ∧ byte.allocation = 3 ∧ byte.offset < 4 then
    .event 26
  else if !isBuggy ∧ byte.allocation = 3 ∧ 4 ≤ byte.offset ∧ byte.offset < 8 then
    .event 35
  else .initial

private noncomputable def witnessThreadEvents (p : Params) (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (isBuggy : Bool) (b : Cta) (l : Lane) (val partnerSq : ℝ) : List (Event SymbolicByte) :=
  let bIn := if isBuggy then Buffer.in0 else Buffer.inFor b
  let bOut := if isBuggy then Buffer.out0 else Buffer.outFor b
  let loadI := if isBuggy then 16 else 15
  let shflI := if isBuggy then 22 else 21
  let storeI := if isBuggy then 29 else 28
  let exitI := if isBuggy then 30 else 29
  [ startEvent b l
  , paramEvent64 b l 1 0 (by decide) (BitVec.ofNat 64 p.xPtr)
  , paramEvent64 b l 2 8 (by decide) (BitVec.ofNat 64 p.outPtr)
  , paramEvent32 b l 3 16 (by decide) p.rowsPerBlock
  , paramEvent32 b l 4 20 (by decide) p.N
  , loadGlobalEvent p b l bIn (noWrap bIn) loadI val
  , shflEvent b l shflI (val * val) partnerSq
  , storeGlobalEvent p b l bOut (noWrap bOut) storeI (threadOutput val partnerSq)
  , exitEvent b l exitI ]

private noncomputable def witnessPrefix (p : Params) (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (isBuggy : Bool) (val partnerSq : Cta → Lane → ℝ) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
  witnessThreadEvents p noWrap isBuggy ⟨0, by decide⟩ ⟨0, by decide⟩
    (val ⟨0, by decide⟩ ⟨0, by decide⟩) (partnerSq ⟨0, by decide⟩ ⟨0, by decide⟩) ++
  witnessThreadEvents p noWrap isBuggy ⟨0, by decide⟩ ⟨1, by decide⟩
    (val ⟨0, by decide⟩ ⟨1, by decide⟩) (partnerSq ⟨0, by decide⟩ ⟨1, by decide⟩) ++
  witnessThreadEvents p noWrap isBuggy ⟨1, by decide⟩ ⟨0, by decide⟩
    (val ⟨1, by decide⟩ ⟨0, by decide⟩) (partnerSq ⟨1, by decide⟩ ⟨0, by decide⟩) ++
  witnessThreadEvents p noWrap isBuggy ⟨1, by decide⟩ ⟨1, by decide⟩
    (val ⟨1, by decide⟩ ⟨1, by decide⟩) (partnerSq ⟨1, by decide⟩ ⟨1, by decide⟩) ++
  [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]

private structure WitnessSetup where
  prog : List Instruction
  p : Params
  profile : MachineProfile
  initial : InitialMemory
  x : Cta → Lane → ℝ
  isBuggy : Bool
  val : Cta → Lane → ℝ
  partnerSq : Cta → Lane → ℝ
  obsMem : InitialMemory
  pre : Pre p initial x
  hpartner : ∀ b l, partnerSq b l = val b (wOtherLane l) * val b (wOtherLane l)
  hloadVal : ∀ b l i,
    initial ⟨(if isBuggy then Buffer.in0 else Buffer.inFor b).alloc, 4 * l.val + i.val⟩ =
      realBytes .f32 (val b l) i
  hobsStore : ∀ b l i,
    obsMem ⟨(if isBuggy then Buffer.out0 else Buffer.outFor b).alloc, 4 * l.val + i.val⟩ =
      realBytes .f32 (threadOutput (val b l) (partnerSq b l)) i
  hobsInit : ∀ byte, selectedSource isBuggy byte = .initial → obsMem byte = initial byte
  exec : ExecutionCandidate ⟨prog, geometry, profile, memory p, initial⟩
  hcomp : exec.Complete
  hev : ∀ b l, exec.threadEvents (coord b l) =
    witnessThreadEvents p pre.noWrap isBuggy b l (val b l) (partnerSq b l)

private def WitnessSetup.kernel (S : WitnessSetup) : KernelLaunch :=
  ⟨S.prog, geometry, S.profile, memory S.p, S.initial⟩

private def WitnessSetup.obs (S : WitnessSetup) : ObservedExecution S.kernel :=
  ⟨S.exec, observationDomain S.p S.pre.noWrap S.pre.disjoint, S.obsMem⟩

private noncomputable def WitnessSetup.pfx (S : WitnessSetup) : List (Event SymbolicByte) :=
  witnessPrefix S.p S.pre.noWrap S.isBuggy S.val S.partnerSq

private noncomputable def WitnessSetup.threadEv (S : WitnessSetup) (t : Fin 4) (k : Fin 9) :
    Event SymbolicByte :=
  let b := ctaOf t; let l := laneOf t
  let bIn := if S.isBuggy then Buffer.in0 else Buffer.inFor b
  let bOut := if S.isBuggy then Buffer.out0 else Buffer.outFor b
  let loadI := if S.isBuggy then 16 else 15
  let shflI := if S.isBuggy then 22 else 21
  let storeI := if S.isBuggy then 29 else 28
  let exitI := if S.isBuggy then 30 else 29
  match k with
  | ⟨0, _⟩ => startEvent b l
  | ⟨1, _⟩ => paramEvent64 b l 1 0 (by decide) (BitVec.ofNat 64 S.p.xPtr)
  | ⟨2, _⟩ => paramEvent64 b l 2 8 (by decide) (BitVec.ofNat 64 S.p.outPtr)
  | ⟨3, _⟩ => paramEvent32 b l 3 16 (by decide) S.p.rowsPerBlock
  | ⟨4, _⟩ => paramEvent32 b l 4 20 (by decide) S.p.N
  | ⟨5, _⟩ => loadGlobalEvent S.p b l bIn (S.pre.noWrap bIn) loadI (S.val b l)
  | ⟨6, _⟩ => shflEvent b l shflI (S.val b l * S.val b l) (S.partnerSq b l)
  | ⟨7, _⟩ => storeGlobalEvent S.p b l bOut (S.pre.noWrap bOut) storeI (threadOutput (S.val b l) (S.partnerSq b l))
  | ⟨8, _⟩ => exitEvent b l exitI

private def WitnessSetup.threadInst (S : WitnessSetup) (k : Fin 9) : Nat :=
  match k with
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => if S.isBuggy then 16 else 15
  | ⟨6, _⟩ => if S.isBuggy then 22 else 21
  | ⟨7, _⟩ => if S.isBuggy then 29 else 28
  | ⟨8, _⟩ => if S.isBuggy then 30 else 29

private theorem WitnessSetup.threadInst_strictMono (S : WitnessSetup) {k1 k2 : Fin 9} (h : k1 < k2) :
    S.threadInst k1 < S.threadInst k2 := by
  cases hbug : S.isBuggy <;> fin_cases k1 <;> fin_cases k2 <;> simp [WitnessSetup.threadInst, hbug] at h ⊢

private theorem WitnessSetup.threadEv_pp (S : WitnessSetup) (t : Fin 4) (k : Fin 9) :
    (S.threadEv t k).programPoint = some ⟨thread (ctaOf t) (laneOf t), S.threadInst k, 0, 0⟩ := by
  fin_cases k <;>
    simp [WitnessSetup.threadEv, WitnessSetup.threadInst, Event.programPoint, EventOrigin.programPoint,
      startEvent, paramEvent64, paramEvent32, loadGlobalEvent, shflEvent, shflEventScalar,
      storeGlobalEvent, exitEvent]

private noncomputable def WitnessSetup.witness (S : WitnessSetup) : ConsistencyWitness :=
  let base := S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
  { rf := fun byte source read => source = selectedSource S.isBuggy byte ∧ base.toByteGraph.readsByte read byte
    co := fun byte source target =>
      source = .initial ∧ ∃ write value, target = .event write ∧ base.toByteGraph.writes write byte value
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := ExecutionGraph.emptyMBarrierMatching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

private theorem WitnessSetup.obs_events (S : WitnessSetup) :
    S.obs.events =
      S.pfx ++ (observationSites S.p).map (fun site =>
        observerEvent geometry.launch site (S.obsMem site.physical)) := by
  have hex : S.exec.events =
      witnessThreadEvents S.p S.pre.noWrap S.isBuggy ⟨0, by decide⟩ ⟨0, by decide⟩
        (S.val ⟨0, by decide⟩ ⟨0, by decide⟩) (S.partnerSq ⟨0, by decide⟩ ⟨0, by decide⟩) ++
      witnessThreadEvents S.p S.pre.noWrap S.isBuggy ⟨0, by decide⟩ ⟨1, by decide⟩
        (S.val ⟨0, by decide⟩ ⟨1, by decide⟩) (S.partnerSq ⟨0, by decide⟩ ⟨1, by decide⟩) ++
      witnessThreadEvents S.p S.pre.noWrap S.isBuggy ⟨1, by decide⟩ ⟨0, by decide⟩
        (S.val ⟨1, by decide⟩ ⟨0, by decide⟩) (S.partnerSq ⟨1, by decide⟩ ⟨0, by decide⟩) ++
      witnessThreadEvents S.p S.pre.noWrap S.isBuggy ⟨1, by decide⟩ ⟨1, by decide⟩
        (S.val ⟨1, by decide⟩ ⟨1, by decide⟩) (S.partnerSq ⟨1, by decide⟩ ⟨1, by decide⟩) := by
    simp only [ExecutionCandidate.events, geometry_threadCoords, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    rw [S.hev, S.hev, S.hev, S.hev]
  simp only [WitnessSetup.obs, WitnessSetup.pfx, WitnessSetup.kernel, ObservedExecution.events,
    ObservedExecution.observerEvents, observationDomain, witnessPrefix, hex, List.append_assoc]

private theorem WitnessSetup.pfx_len (S : WitnessSetup) : S.pfx.length = 38 := by
  simp [WitnessSetup.pfx, witnessPrefix, witnessThreadEvents]

private theorem WitnessSetup.pfx_thread (S : WitnessSetup) (t : Fin 4) (k : Fin 9) :
    S.pfx[1 + 9 * t.val + k.val]? = some (S.threadEv t k) := by
  fin_cases t <;> fin_cases k <;>
    simp [WitnessSetup.pfx, witnessPrefix, witnessThreadEvents, WitnessSetup.threadEv, ctaOf, laneOf]

private theorem WitnessSetup.pfx_get (S : WitnessSetup) (id : Nat) (hi : id < 38) :
    (id = 0 ∧ S.pfx[id]? = some ⟨.boundary geometry.launch, .boundary .kernelStart⟩) ∨
    (∃ (t : Fin 4) (k : Fin 9), id = 1 + 9 * t.val + k.val ∧ S.pfx[id]? = some (S.threadEv t k)) ∨
    (id = 37 ∧ S.pfx[id]? = some ⟨.boundary geometry.launch, .boundary .kernelEnd⟩) := by
  by_cases h0 : id = 0
  · subst h0; left; exact ⟨rfl, by simp [WitnessSetup.pfx, witnessPrefix]⟩
  · by_cases h37 : id = 37
    · subst h37; right; right; exact ⟨rfl, by simp [WitnessSetup.pfx, witnessPrefix, witnessThreadEvents]⟩
    · right; left
      let t : Fin 4 := ⟨(id - 1) / 9, by omega⟩
      let k : Fin 9 := ⟨(id - 1) % 9, by omega⟩
      have hid : id = 1 + 9 * t.val + k.val := by dsimp [t, k]; omega
      exact ⟨t, k, hid, by rw [hid]; exact S.pfx_thread t k⟩

private theorem WitnessSetup.event_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    (id = 0 ∧ ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩) ∨
    (∃ (t : Fin 4) (k : Fin 9), id = 1 + 9 * t.val + k.val ∧ ev = S.threadEv t k) ∨
    (id = 37 ∧ ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩) ∨
    (38 ≤ id ∧ ∃ site ∈ observationSites S.p,
      ev = observerEvent geometry.launch site (S.obsMem site.physical)) := by
  have he' : S.obs.events[id]? = some ev := he
  by_cases hi : id < 38
  · rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; exact hi)] at he'
    rcases S.pfx_get id hi with ⟨rfl, hp⟩ | ⟨t, k, hid, hp⟩ | ⟨rfl, hp⟩
    · left; exact ⟨rfl, Option.some.inj (he'.symm.trans hp)⟩
    · right; left; exact ⟨t, k, hid, Option.some.inj (he'.symm.trans hp)⟩
    · right; right; left; exact ⟨rfl, Option.some.inj (he'.symm.trans hp)⟩
  · right; right; right
    refine ⟨by omega, ?_⟩
    rw [S.obs_events, List.getElem?_append_right (by rw [S.pfx_len]; omega)] at he'
    obtain ⟨site, hs, heq⟩ := List.mem_map.mp (List.mem_of_getElem? he')
    exact ⟨site, hs, heq.symm⟩

private theorem WitnessSetup.thread_event_at (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (t : Fin 4) (k : Fin 9) :
    (S.obs.toGraph rf co sc).event? (1 + 9 * t.val + k.val) = some (S.threadEv t k) := by
  change S.obs.events[1 + 9 * t.val + k.val]? = _
  have hlt : 1 + 9 * t.val + k.val < 38 := by have := t.isLt; have := k.isLt; omega
  rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; exact hlt)]
  exact S.pfx_thread t k

private theorem WitnessSetup.simple (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    SimpleEvents (S.obs.toGraph rf co sc) := by
  intro id ev he
  rcases S.event_cases rf co sc id ev he with ⟨_, rfl⟩ | ⟨t, k, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · simp [SimpleEvent]
  · fin_cases k <;> simp [SimpleEvent, WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
      loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent]
  · simp [SimpleEvent]
  · simp [SimpleEvent, observerEvent]

private theorem WitnessSetup.no_release (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    ev.hasRelease = false := by
  rcases S.event_cases rf co sc id ev he with ⟨_, rfl⟩ | ⟨t, k, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · rfl
  · fin_cases k <;> simp [Event.hasRelease, WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
      loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent]
  · rfl
  · rfl

private theorem WitnessSetup.ownership (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).eventOwnership := by
  intro id ev he
  rcases S.event_cases rf co sc id ev he with ⟨_, rfl⟩ | ⟨t, k, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant]
  · fin_cases k <;> simp [Event.ownershipOK, Event.memory?, EventOrigin.participant,
      WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
      loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

private theorem WitnessSetup.programPoints_unique (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).uniqueProgramPoints := by
  intro a b pt ha hb
  simp only [ExecutionGraph.programPoint] at ha hb
  cases hea : (S.obs.toGraph rf co sc).event? a with
  | none => simp [hea] at ha
  | some eva =>
    cases heb : (S.obs.toGraph rf co sc).event? b with
    | none => simp [heb] at hb
    | some evb =>
      simp only [hea, Option.bind_some] at ha
      simp only [heb, Option.bind_some] at hb
      rcases S.event_cases rf co sc a eva hea with ⟨_, rfl⟩ | ⟨ta, ka, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp [Event.programPoint, EventOrigin.programPoint] at ha
      · rcases S.event_cases rf co sc b evb heb with ⟨_, rfl⟩ | ⟨tb, kb, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp [Event.programPoint, EventOrigin.programPoint] at hb
        · rw [S.threadEv_pp] at ha hb
          have hpt := Option.some.inj (ha.trans hb.symm)
          have ht : ta = tb := wThread_inj (congrArg ProgramPoint.thread hpt)
          subst tb
          have hi : S.threadInst ka = S.threadInst kb := congrArg ProgramPoint.instruction hpt
          have hk : ka = kb := by
            rcases Nat.lt_trichotomy ka.val kb.val with h | h | h
            · exact False.elim (Nat.ne_of_lt (S.threadInst_strictMono h) hi)
            · exact Fin.ext h
            · exact False.elim (Nat.ne_of_gt (S.threadInst_strictMono h) hi)
          subst kb; rfl
        · simp [Event.programPoint, EventOrigin.programPoint] at hb
        · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hb
      · simp [Event.programPoint, EventOrigin.programPoint] at ha
      · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at ha

private theorem WitnessSetup.po_info (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (a b : Nat) (h : (S.obs.toGraph rf co sc).po a b) :
    ∃ (t : Fin 4) (ka kb : Fin 9),
      a = 1 + 9 * t.val + ka.val ∧ b = 1 + 9 * t.val + kb.val ∧ ka.val < kb.val := by
  obtain ⟨pa, pb, ha, hb, hth, hord⟩ := h
  simp only [ExecutionGraph.programPoint] at ha hb
  cases hea : (S.obs.toGraph rf co sc).event? a with
  | none => simp [hea] at ha
  | some eva =>
    cases heb : (S.obs.toGraph rf co sc).event? b with
    | none => simp [heb] at hb
    | some evb =>
      simp only [hea, Option.bind_some] at ha
      simp only [heb, Option.bind_some] at hb
      rcases S.event_cases rf co sc a eva hea with ⟨_, rfl⟩ | ⟨ta, ka, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp [Event.programPoint, EventOrigin.programPoint] at ha
      · rcases S.event_cases rf co sc b evb heb with ⟨_, rfl⟩ | ⟨tb, kb, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
        · simp [Event.programPoint, EventOrigin.programPoint] at hb
        · rw [S.threadEv_pp] at ha hb; cases ha; cases hb
          have ht : ta = tb := wThread_inj hth; subst tb
          have hlt : S.threadInst ka < S.threadInst kb := by
            rcases hord with h | ⟨_, h⟩
            · exact h
            · rcases h with h | ⟨_, h⟩ <;> omega
          have hkl : ka.val < kb.val := by
            by_contra hge
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
            · have : ka = kb := Fin.ext heq.symm; subst kb; omega
            · have := S.threadInst_strictMono (k1 := kb) (k2 := ka) hgt; omega
          exact ⟨ta, ka, kb, rfl, rfl, hkl⟩
        · simp [Event.programPoint, EventOrigin.programPoint] at hb
        · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hb
      · simp [Event.programPoint, EventOrigin.programPoint] at ha
      · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at ha

private theorem WitnessSetup.po_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (a b : Nat) (h : (S.obs.toGraph rf co sc).po a b) : a < b := by
  obtain ⟨t, ka, kb, rfl, rfl, hlt⟩ := S.po_info rf co sc a b h; omega

private theorem WitnessSetup.completion_info (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (a b : Nat) (h : (S.obs.toGraph rf co sc).completionSW a b) :
    a < b ∧ (a = 0 ∨ 37 ≤ b) := by
  rcases h with ⟨eva, evb, _, _, ha, hb, _, hka, _, hkb, _⟩ |
      ⟨eva, evb, _, _, ha, hb, _, hka, hob, _⟩ |
      ⟨eva, evb, _, _, ha, hb, _, hka, _, hkb, _⟩ |
      ⟨eva, evb, _, _, _, _, _, ha, hb, hoa, _, _, _⟩
  · rcases S.event_cases rf co sc a eva ha with ⟨_, rfl⟩ | ⟨ta, ka, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp at hka
    · rcases S.event_cases rf co sc b evb hb with ⟨_, rfl⟩ | ⟨_, kb, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp at hkb
      · fin_cases kb <;> simp [WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
          loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent] at hkb
      · exact ⟨by have := ta.isLt; have := ka.isLt; omega, Or.inr (Nat.le_refl 37)⟩
      · simp [observerEvent] at hkb
    · simp at hka
    · simp [observerEvent] at hka
  · rcases S.event_cases rf co sc a eva ha with ⟨_, rfl⟩ | ⟨_, ka, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp at hka
    · fin_cases ka <;> simp [WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
        loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent] at hka
    · rcases S.event_cases rf co sc b evb hb with ⟨_, rfl⟩ | ⟨_, kb, _, rfl⟩ | ⟨_, rfl⟩ | ⟨h38, _, _, rfl⟩
      · simp at hob
      · fin_cases kb <;> simp [WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
          loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent] at hob
      · simp at hob
      · exact ⟨by omega, Or.inr (by omega)⟩
    · simp [observerEvent] at hka
  · rcases S.event_cases rf co sc a eva ha with ⟨rfl, rfl⟩ | ⟨_, ka, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · rcases S.event_cases rf co sc b evb hb with ⟨_, rfl⟩ | ⟨tb, kb, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · simp at hkb
      · exact ⟨by omega, Or.inl rfl⟩
      · simp at hkb
      · simp [observerEvent] at hkb
    · fin_cases ka <;> simp [WitnessSetup.threadEv, startEvent, paramEvent64, paramEvent32,
        loadGlobalEvent, shflEvent, shflEventScalar, storeGlobalEvent, exitEvent] at hka
    · simp at hka
    · simp [observerEvent] at hka
  · exfalso
    exact SimpleEvents.no_asynchronous (S.obs.toGraph rf co sc) (S.simple rf co sc) a eva _ _ _ _ ha hoa

private theorem WitnessSetup.writes_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (wid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.obs.toGraph rf co sc).toByteGraph.writes wid byte v) :
    ∃ (t : Fin 4) (i : Fin 4),
      wid = 1 + 9 * t.val + 7 ∧
      byte = ⟨(if S.isBuggy then Buffer.out0 else Buffer.outFor (ctaOf t)).alloc,
              4 * (laneOf t).val + i.val⟩ ∧
      v = realBytes .f32 (threadOutput (S.val (ctaOf t) (laneOf t)) (S.partnerSq (ctaOf t) (laneOf t))) i := by
  obtain ⟨op, hm, acc, hwr, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hm
  cases he : (S.obs.toGraph rf co sc).event? wid with
  | none => simp [he] at hm
  | some ev =>
    simp only [he, Option.bind_some] at hm
    rcases S.event_cases rf co sc wid ev he with ⟨_, rfl⟩ | ⟨t, k, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp [Event.memory?] at hm
    · fin_cases k
      · simp [WitnessSetup.threadEv, startEvent, Event.memory?] at hm
      · simp [WitnessSetup.threadEv, paramEvent64, Event.memory?] at hm; subst hm; simp at hwr
      · simp [WitnessSetup.threadEv, paramEvent64, Event.memory?] at hm; subst hm; simp at hwr
      · simp [WitnessSetup.threadEv, paramEvent32, Event.memory?] at hm; subst hm; simp at hwr
      · simp [WitnessSetup.threadEv, paramEvent32, Event.memory?] at hm; subst hm; simp at hwr
      · simp [WitnessSetup.threadEv, loadGlobalEvent, Event.memory?] at hm; subst hm; simp at hwr
      · simp [WitnessSetup.threadEv, shflEvent, shflEventScalar, Event.memory?] at hm
      · simp only [WitnessSetup.threadEv, storeGlobalEvent, Event.memory?, Option.some.injEq] at hm
        subst hm; simp only [Option.some.injEq] at hwr; subst hwr
        change (globalAccessF32 S.p _ (laneOf t) _ _).atPhysical (memory S.p).layout byte v at hat
        rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint] at hat
        obtain ⟨i, hb, hv⟩ := hat
        exact ⟨t, i, rfl, hb, hv⟩
      · simp [WitnessSetup.threadEv, exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · simp [observerEvent, Event.memory?] at hm; subst hm; simp at hwr

private theorem WitnessSetup.selected_of_write (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (wid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.obs.toGraph rf co sc).toByteGraph.writes wid byte v) :
    selectedSource S.isBuggy byte ≠ .initial := by
  obtain ⟨t, i, _, rfl, _⟩ := S.writes_cases rf co sc wid byte v hw
  cases hbug : S.isBuggy <;> fin_cases t <;> fin_cases i <;>
    simp [selectedSource, ctaOf, laneOf, Buffer.outFor, Buffer.alloc]

private theorem WitnessSetup.read_values (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (rid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : (S.obs.toGraph rf co sc).toByteGraph.reads rid byte v) :
    (selectedSource S.isBuggy byte = .initial ∧ v = S.initial byte) ∨
    (∃ wr, selectedSource S.isBuggy byte = .event wr ∧ wr < rid ∧ 38 ≤ rid ∧
      (S.obs.toGraph rf co sc).toByteGraph.writes wr byte v) := by
  obtain ⟨op, hm, acc, hrd, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hm
  cases he : (S.obs.toGraph rf co sc).event? rid with
  | none => simp [he] at hm
  | some ev =>
    simp only [he, Option.bind_some] at hm
    rcases S.event_cases rf co sc rid ev he with ⟨_, rfl⟩ | ⟨t, k, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨h38, site, hs, rfl⟩
    · simp [Event.memory?] at hm
    · fin_cases k
      · simp [WitnessSetup.threadEv, startEvent, Event.memory?] at hm
      · simp only [WitnessSetup.threadEv, paramEvent64, Event.memory?, Option.some.injEq] at hm
        subst hm; simp only [Option.some.injEq] at hrd; subst hrd
        change (paramAccess64 0 _ _).atPhysical (memory S.p).layout byte v at hat
        rw [param64_atPhysical_iff] at hat; obtain ⟨i, rfl, rfl⟩ := hat
        left; refine ⟨by simp [selectedSource], ?_⟩
        simpa [parameterByte] using (S.pre.parameterBytes ⟨0 + i.val, by have := i.isLt; omega⟩).symm
      · simp only [WitnessSetup.threadEv, paramEvent64, Event.memory?, Option.some.injEq] at hm
        subst hm; simp only [Option.some.injEq] at hrd; subst hrd
        change (paramAccess64 8 _ _).atPhysical (memory S.p).layout byte v at hat
        rw [param64_atPhysical_iff] at hat; obtain ⟨i, rfl, rfl⟩ := hat
        left; refine ⟨by simp [selectedSource], ?_⟩
        have hpb := S.pre.parameterBytes ⟨8 + i.val, by have := i.isLt; omega⟩
        have h1 : ¬ (8 + i.val < 8) := by omega
        have h2 : 8 + i.val < 16 := by have := i.isLt; omega
        simp only [parameterByte, h1, h2, ↓reduceDIte] at hpb
        have hi : (⟨8 + i.val - 8, by omega⟩ : Fin 8) = i := Fin.ext (by dsimp; omega)
        rw [hi] at hpb; exact hpb.symm
      · simp only [WitnessSetup.threadEv, paramEvent32, Event.memory?, Option.some.injEq] at hm
        subst hm; simp only [Option.some.injEq] at hrd; subst hrd
        change (paramAccess32 16 _ _).atPhysical (memory S.p).layout byte v at hat
        rw [param32_atPhysical_iff] at hat; obtain ⟨i, rfl, rfl⟩ := hat
        left; refine ⟨by simp [selectedSource], ?_⟩
        have hpb := S.pre.parameterBytes ⟨16 + i.val, by have := i.isLt; omega⟩
        have h1 : ¬ (16 + i.val < 8) := by omega
        have h2 : ¬ (16 + i.val < 16) := by omega
        have h3 : 16 + i.val < 20 := by have := i.isLt; omega
        simp only [parameterByte, h1, h2, h3, ↓reduceDIte] at hpb
        have hi : (⟨16 + i.val - 16, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
        rw [hi] at hpb; exact hpb.symm
      · simp only [WitnessSetup.threadEv, paramEvent32, Event.memory?, Option.some.injEq] at hm
        subst hm; simp only [Option.some.injEq] at hrd; subst hrd
        change (paramAccess32 20 _ _).atPhysical (memory S.p).layout byte v at hat
        rw [param32_atPhysical_iff] at hat; obtain ⟨i, rfl, rfl⟩ := hat
        left; refine ⟨by simp [selectedSource], ?_⟩
        have hpb := S.pre.parameterBytes ⟨20 + i.val, by have := i.isLt; omega⟩
        have h1 : ¬ (20 + i.val < 8) := by omega
        have h2 : ¬ (20 + i.val < 16) := by omega
        have h3 : ¬ (20 + i.val < 20) := by omega
        simp only [parameterByte, h1, h2, h3, ↓reduceDIte] at hpb
        have hi : (⟨20 + i.val - 20, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
        rw [hi] at hpb; exact hpb.symm
      · simp only [WitnessSetup.threadEv, loadGlobalEvent, Event.memory?, Option.some.injEq] at hm
        subst hm; simp only [Option.some.injEq] at hrd; subst hrd
        change (globalAccessF32 S.p _ (laneOf t) _ _).atPhysical (memory S.p).layout byte v at hat
        rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint] at hat
        obtain ⟨i, rfl, rfl⟩ := hat
        left
        refine ⟨?_, (S.hloadVal (ctaOf t) (laneOf t) i).symm⟩
        cases S.isBuggy <;> fin_cases t <;> simp [selectedSource, ctaOf, Buffer.inFor, Buffer.alloc]
      · simp [WitnessSetup.threadEv, shflEvent, shflEventScalar, Event.memory?] at hm
      · simp [WitnessSetup.threadEv, storeGlobalEvent, Event.memory?] at hm; subst hm; simp at hrd
      · simp [WitnessSetup.threadEv, exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · simp only [observerEvent, Event.memory?, Option.some.injEq] at hm
      subst hm; simp only [Option.some.injEq] at hrd; subst hrd
      change ({ footprint := singletonFootprint site.address, payload := fun _ => S.obsMem site.physical } :
        MemoryAccess SymbolicByte).atPhysical (memory S.p).layout byte v at hat
      rw [access_atPhysical_iff] at hat
      obtain ⟨j, hlay, hv⟩ := hat
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := j.isLt; simp [singletonFootprint] at this; omega)
      subst hj
      have hba : (singletonFootprint site.address).byteAt ⟨0, Nat.zero_lt_one⟩ = site.address := by
        simp [singletonFootprint, Footprint.byteAt]
      rw [hba] at hlay
      have hres := (observationDomain S.p S.pre.noWrap S.pre.disjoint).resolved site hs
      change (memory S.p).layout site.address = some site.physical at hres
      rw [hres] at hlay
      have hbyte : site.physical = byte := Option.some.inj hlay
      have hv' : v = S.obsMem byte := by rw [← hbyte]; exact hv.symm
      subst hv'
      have hwrAt : ∀ (t : Fin 4) (i : Fin 4),
          byte = ⟨(if S.isBuggy then Buffer.out0 else Buffer.outFor (ctaOf t)).alloc,
                  4 * (laneOf t).val + i.val⟩ →
          (S.obs.toGraph rf co sc).toByteGraph.writes (1 + 9 * t.val + 7) byte (S.obsMem byte) := by
        intro t i hbeq
        have hew := S.thread_event_at rf co sc t ⟨7, by decide⟩
        refine ⟨⟨.gpuThread (thread (ctaOf t) (laneOf t)), .store, ⟨.weak, none, .generic⟩, none,
            some (globalAccessF32 S.p (if S.isBuggy then Buffer.out0 else Buffer.outFor (ctaOf t))
              (laneOf t) (S.pre.noWrap _) (threadOutput (S.val (ctaOf t) (laneOf t)) (S.partnerSq (ctaOf t) (laneOf t))))⟩,
          ?_, _, rfl, ?_⟩
        · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hew, WitnessSetup.threadEv,
            storeGlobalEvent, Event.memory?]
        · change (globalAccessF32 S.p _ (laneOf t) _ _).atPhysical (memory S.p).layout byte (S.obsMem byte)
          rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint]
          exact ⟨i, hbeq, by rw [hbeq]; exact S.hobsStore (ctaOf t) (laneOf t) i⟩
      by_cases hsel : selectedSource S.isBuggy byte = .initial
      · left; exact ⟨hsel, S.hobsInit byte hsel⟩
      · right
        cases hbug : S.isBuggy
        · simp only [selectedSource, hbug, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and] at hsel ⊢
          split_ifs at hsel ⊢ with h20 h21 h30 h31
          · exact ⟨8, rfl, by omega, h38, hwrAt ⟨0, by decide⟩ ⟨byte.offset, h20.2⟩
              (by rcases byte with ⟨a, o⟩; dsimp at h20; simp [ctaOf, laneOf, Buffer.outFor, Buffer.alloc, hbug, h20.1])⟩
          · exact ⟨17, rfl, by omega, h38, hwrAt ⟨1, by decide⟩ ⟨byte.offset - 4, by omega⟩
              (by rcases byte with ⟨a, o⟩; dsimp at h21; simp [ctaOf, laneOf, Buffer.outFor, Buffer.alloc, hbug, h21.1]; omega)⟩
          · exact ⟨26, rfl, by omega, h38, hwrAt ⟨2, by decide⟩ ⟨byte.offset, h30.2⟩
              (by rcases byte with ⟨a, o⟩; dsimp at h30; simp [ctaOf, laneOf, Buffer.outFor, Buffer.alloc, hbug, h30.1])⟩
          · exact ⟨35, rfl, by omega, h38, hwrAt ⟨3, by decide⟩ ⟨byte.offset - 4, by omega⟩
              (by rcases byte with ⟨a, o⟩; dsimp at h31; simp [ctaOf, laneOf, Buffer.outFor, Buffer.alloc, hbug, h31.1]; omega)⟩
          · exact False.elim (hsel rfl)
        · simp only [selectedSource, hbug, ↓reduceIte, Bool.not_true, Bool.false_eq_true, false_and] at hsel ⊢
          split_ifs at hsel ⊢ with h20 h21
          · exact ⟨26, rfl, by omega, h38, hwrAt ⟨2, by decide⟩ ⟨byte.offset, h20.2⟩
              (by rcases byte with ⟨a, o⟩; dsimp at h20; simp [laneOf, Buffer.alloc, hbug, h20.1])⟩
          · exact ⟨35, rfl, by omega, h38, hwrAt ⟨3, by decide⟩ ⟨byte.offset - 4, by omega⟩
              (by rcases byte with ⟨a, o⟩; dsimp at h21; simp [laneOf, Buffer.alloc, hbug, h21.1]; omega)⟩
          · exact False.elim (hsel rfl)

private theorem WitnessSetup.shuffle_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (pt : ProgramPoint) (rec : ShuffleRecord)
    (h : (S.obs.toGraph rf co sc).shuffle? id = some (pt, rec)) :
    ∃ t : Fin 4,
      id = 1 + 9 * t.val + 6 ∧
      pt = ⟨thread (ctaOf t) (laneOf t), if S.isBuggy then 22 else 21, 0, 0⟩ ∧
      rec = ⟨.butterfly, ⟨1, 31, 3⟩,
        .real .f32 (S.val (ctaOf t) (laneOf t) * S.val (ctaOf t) (laneOf t)),
        .real .f32 (S.partnerSq (ctaOf t) (laneOf t))⟩ := by
  simp only [ExecutionGraph.shuffle?] at h
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    rcases S.event_cases rf co sc id ev he with ⟨_, rfl⟩ | ⟨t, k, rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp [Event.shuffle?] at h
    · fin_cases k
      · simp [WitnessSetup.threadEv, startEvent, Event.shuffle?] at h
      · simp [WitnessSetup.threadEv, paramEvent64, Event.shuffle?] at h
      · simp [WitnessSetup.threadEv, paramEvent64, Event.shuffle?] at h
      · simp [WitnessSetup.threadEv, paramEvent32, Event.shuffle?] at h
      · simp [WitnessSetup.threadEv, paramEvent32, Event.shuffle?] at h
      · simp [WitnessSetup.threadEv, loadGlobalEvent, Event.shuffle?] at h
      · simp only [WitnessSetup.threadEv, shflEvent, shflEventScalar, Event.shuffle?,
          Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨t, rfl, h.1.symm, h.2.symm⟩
      · simp [WitnessSetup.threadEv, storeGlobalEvent, Event.shuffle?] at h
      · simp [WitnessSetup.threadEv, exitEvent, Event.shuffle?] at h
    · simp [Event.shuffle?] at h
    · simp [observerEvent, Event.shuffle?] at h

private theorem WitnessSetup.shuffle_rules (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).ShuffleRules geometry ⟨fun _ => 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro id pt rec h
    obtain ⟨t, _, rfl, rfl⟩ := S.shuffle_cases rf co sc id pt rec h
    change (3#32).getLsbD (thread (ctaOf t) (laneOf t)).lane.val = true
    fin_cases t <;> decide
  · intro a b pa pb ra rb ha hb hth _
    obtain ⟨ta, rfl, rfl, _⟩ := S.shuffle_cases rf co sc a pa ra ha
    obtain ⟨tb, rfl, rfl, _⟩ := S.shuffle_cases rf co sc b pb rb hb
    have ht : ta = tb := wThread_inj hth
    subst tb; rfl
  · intro a b pa pb ra rb ha hb hpo
    obtain ⟨ta, rfl, rfl, _⟩ := S.shuffle_cases rf co sc a pa ra ha
    obtain ⟨tb, rfl, rfl, _⟩ := S.shuffle_cases rf co sc b pb rb hb
    obtain ⟨t, ka, kb, h1, h2, hlt⟩ := S.po_info rf co sc _ _ hpo
    have hta : ta.val = t.val := by have := ka.isLt; omega
    have htb : tb.val = t.val := by have := kb.isLt; omega
    have hka : ka.val = 6 := by omega
    have hkb : kb.val = 6 := by omega
    omega
  · intro a b pa pb ra rb ha hb _ _
    obtain ⟨_, _, _, rfl⟩ := S.shuffle_cases rf co sc a pa ra ha
    obtain ⟨_, _, _, rfl⟩ := S.shuffle_cases rf co sc b pb rb hb
    exact ⟨rfl, rfl⟩
  · intro id pt rec h th hmem _ _
    obtain ⟨_, _, rfl, rfl⟩ := S.shuffle_cases rf co sc id pt rec h
    left
    have hthreads : geometry.threads =
        [thread (ctaOf ⟨0, by decide⟩) (laneOf ⟨0, by decide⟩),
         thread (ctaOf ⟨1, by decide⟩) (laneOf ⟨1, by decide⟩),
         thread (ctaOf ⟨2, by decide⟩) (laneOf ⟨2, by decide⟩),
         thread (ctaOf ⟨3, by decide⟩) (laneOf ⟨3, by decide⟩)] := by decide
    rw [hthreads] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hthEx : ∃ tb : Fin 4, thread (ctaOf tb) (laneOf tb) = th := by
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by decide⟩, rfl⟩
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
      · exact ⟨⟨3, by decide⟩, rfl⟩
    obtain ⟨tb, rfl⟩ := hthEx
    have hew := S.thread_event_at rf co sc tb ⟨6, by decide⟩
    refine ⟨1 + 9 * tb.val + 6,
      ⟨thread (ctaOf tb) (laneOf tb), if S.isBuggy then 22 else 21, 0, 0⟩,
      ⟨.butterfly, ⟨1, 31, 3⟩,
        .real .f32 (S.val (ctaOf tb) (laneOf tb) * S.val (ctaOf tb) (laneOf tb)),
        .real .f32 (S.partnerSq (ctaOf tb) (laneOf tb))⟩, ?_, rfl, rfl⟩
    simp [ExecutionGraph.shuffle?, hew, WitnessSetup.threadEv, shflEvent, shflEventScalar, Event.shuffle?]
  · intro a b pa pb ra rb ha hb hsame _ hpart _
    obtain ⟨ta, _, rfl, rfl⟩ := S.shuffle_cases rf co sc a pa ra ha
    obtain ⟨tb, _, rfl, rfl⟩ := S.shuffle_cases rf co sc b pb rb hb
    have hcta : ctaOf ta = ctaOf tb := by
      have := hsame.1
      fin_cases ta <;> fin_cases tb <;>
        simp [ctaOf, laneOf, thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear] at this ⊢
    have hlane : laneOf tb = wOtherLane (laneOf ta) := by
      fin_cases ta <;> fin_cases tb <;>
        simp [ctaOf, laneOf, wOtherLane, thread, geometry, coord, LaunchGeometry.threadId,
          Coord3.linear, shufflePartner] at hpart hcta ⊢
    rw [S.hpartner (ctaOf ta) (laneOf ta), hcta, hlane]

private theorem WitnessSetup.no_store_to_store_cause (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (hrf_ge : ∀ byte w r, rf byte (.event w) r → 38 ≤ r)
    (hnoSC : ∀ x y, ¬ sc x y)
    (byte : PhysicalByte) (x y : Nat) (vx vy : SymbolicByte)
    (hx : (S.obs.toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : (S.obs.toGraph rf co sc).toByteGraph.writes y byte vy)
    (hc : (S.obs.toGraph rf co sc).wgmmaAwareCause ⟨fun _ => 0⟩ ExecutionGraph.emptyMBarrierMatching byte x y) :
    False := by
  let g := S.obs.toGraph rf co sc
  have simple := S.simple rf co sc
  have hcompFwd : ∀ a b, g.completionSW a b → a < b := fun a b h => (S.completion_info rf co sc a b h).1
  have hbaseFwd := SimpleEvents.base_forward g simple (S.no_release rf co sc) hnoSC
    (S.po_forward rf co sc) hcompFwd ⟨fun _ => 0⟩ ExecutionGraph.emptyMBarrierMatching
  obtain ⟨tx, _, hxe, _, _⟩ := S.writes_cases rf co sc x byte vx hx
  obtain ⟨ty, _, hye, _, _⟩ := S.writes_cases rf co sc y byte vy hy
  have hbase_inv : ∀ a b, g.wgmmaAwareBaseCausality ⟨fun _ => 0⟩ ExecutionGraph.emptyMBarrierMatching a b →
      1 ≤ a → b < 37 → ∃ t : Fin 4, 1 + 9 * t.val ≤ a ∧ a < 1 + 9 * t.val + 9 ∧
        1 + 9 * t.val ≤ b ∧ b < 1 + 9 * t.val + 9 ∧ a < b := by
    have hcopy_inv : ∀ a b, g.copyAwareBaseCausality ⟨fun _ => 0⟩ ExecutionGraph.emptyMBarrierMatching a b →
        1 ≤ a → b < 37 → ∃ t : Fin 4, 1 + 9 * t.val ≤ a ∧ a < 1 + 9 * t.val + 9 ∧
          1 + 9 * t.val ≤ b ∧ b < 1 + 9 * t.val + 9 ∧ a < b := by
      intro a b hb
      induction hb with
      | edge h =>
        intro ha hb37
        rcases h with hpo | hco
        · obtain ⟨t, ka, kb, rfl, rfl, hlt⟩ := S.po_info rf co sc _ _ hpo
          exact ⟨t, by omega, by have := ka.isLt; omega, by omega, by have := kb.isLt; omega, by omega⟩
        · have hci := (S.completion_info rf co sc _ _ (SimpleEvents.copy_order_completion g simple
            (S.no_release rf co sc) hnoSC _ _ _ _ hco)).2
          omega
      | tail h1 h2 ih =>
        intro ha hb37
        have hlt1 := hbaseFwd _ _ (Rel.TC.edge (Or.inl h1))
        rcases h2 with hpo | hco
        · obtain ⟨t2, ka, kb, he1, he2, hlt2⟩ := S.po_info rf co sc _ _ hpo
          obtain ⟨t1, h1a, h1b, h1c, h1d, _⟩ := ih ha (by omega)
          have hteq : t1 = t2 := Fin.ext (by have := ka.isLt; omega)
          subst t2
          exact ⟨t1, h1a, h1b, by omega, by have := kb.isLt; omega, by omega⟩
        · have hci := (S.completion_info rf co sc _ _ (SimpleEvents.copy_order_completion g simple
            (S.no_release rf co sc) hnoSC _ _ _ _ hco)).2
          omega
    intro a b hb
    induction hb with
    | edge h =>
      intro ha hb37
      rcases h with hcb | ⟨_, ev, f, _, _, _, he, hk, _⟩
      · exact hcopy_inv _ _ hcb ha hb37
      · exact False.elim (SimpleEvents.no_proxy_kind g simple _ ev f he hk)
    | tail h1 h2 ih =>
      intro ha hb37
      rcases h2 with hcb | ⟨_, ev, f, _, _, _, he, hk, _⟩
      · have hlt2 := hbaseFwd _ _ (Rel.TC.edge (Or.inl hcb))
        obtain ⟨t1, h1a, h1b, h1c, h1d, h1lt⟩ := ih ha (by omega)
        obtain ⟨t2, h2a, h2b, h2c, h2d, h2lt⟩ := hcopy_inv _ _ hcb (by omega) hb37
        have hteq : t1 = t2 := Fin.ext (by omega)
        subst t2
        exact ⟨t1, h1a, h1b, h2c, h2d, by omega⟩
      · exact False.elim (SimpleEvents.no_proxy_kind g simple _ ev f he hk)
  have hobs_ge : ∀ a b, g.toByteGraph.Observation g.po a b → 38 ≤ b := by
    intro a b ho
    induction ho with
    | direct _ hrf => obtain ⟨b', hrf⟩ := hrf; exact hrf_ge b' _ _ hrf
    | throughRMW _ _ _ _ ih => exact ih
  have hproxy_inv : ∀ a b, g.proxyPreservedBaseFor
      (g.wgmmaAwareBaseCausality ⟨fun _ => 0⟩ ExecutionGraph.emptyMBarrierMatching) byte a b →
      1 ≤ a → b < 37 → ∃ t : Fin 4, 1 + 9 * t.val ≤ a ∧ a < 1 + 9 * t.val + 9 ∧
        1 + 9 * t.val ≤ b ∧ b < 1 + 9 * t.val + 9 ∧ a < b := by
    intro a b hp ha hb37
    rcases hp with (hb | hd) | hc'
    · obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := hb
      rcases hp with ⟨_, _, _, hb⟩ | ⟨_, _, _, hb⟩ | ⟨_, f, ⟨ev, r, _, he, hk, _⟩, _⟩ |
          ⟨_, f, ⟨ev, r, _, he, hk, _⟩, _⟩ | ⟨f, _, ⟨ev, r, _, he, hk, _⟩, _⟩
      · exact hbase_inv a b hb ha hb37
      · exact hbase_inv a b hb ha hb37
      · exact False.elim (SimpleEvents.no_proxy_kind g simple f ev r he hk)
      · exact False.elim (SimpleEvents.no_proxy_kind g simple f ev r he hk)
      · exact False.elim (SimpleEvents.no_proxy_kind g simple f ev r he hk)
    · obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, hr, _⟩, _⟩ := hd
      rw [SimpleEvents.no_proxyFence g simple] at hr; cases hr
    · obtain ⟨_, _, _, _, first, finish, _, _, _, _, _, hbef, hcomp, haft⟩ := hc'
      have hge1 : 1 ≤ first := by
        rcases hbef with rfl | h
        · exact ha
        · have := hbaseFwd _ _ h; omega
      have hle : finish ≤ b := by
        rcases haft with rfl | h
        · exact Nat.le_refl _
        · have := hbaseFwd _ _ h; omega
      have hci := (S.completion_info rf co sc first finish hcomp).2
      omega
  have hb := (g.wgmmaAwareCause_iff_without_completions ⟨fun _ => 0⟩ ExecutionGraph.emptyMBarrierMatching
    (SimpleEvents.no_mbarrier g simple) (SimpleEvents.no_asyncWait g simple) byte x y).mp hc
  rcases hb with hp | ⟨mid, ho, hp⟩
  · have hy37 : y < 37 := by have := ty.isLt; omega
    obtain ⟨t, h1, h2, h3, h4, hlt⟩ := hproxy_inv x y hp (by omega) hy37
    have htx : tx = t := Fin.ext (by omega)
    have hty : ty = t := Fin.ext (by omega)
    omega
  · have hmid := hobs_ge x mid ho
    have hy37 : y < 37 := by have := ty.isLt; omega
    obtain ⟨_, _, _, _, _, hlt⟩ := hproxy_inv mid y hp (by omega) hy37
    omega

private theorem WitnessSetup.candidate_constraints (S : WitnessSetup) :
    CandidateConstraints (.single S.obs) S.witness := by
  let g := S.witness.graph (.single S.obs)
  have simple := S.simple S.witness.rf S.witness.co S.witness.sc
  have hrf_info : ∀ byte wr rd, g.rf byte (.event wr) rd → wr < rd ∧ 38 ≤ rd := by
    intro byte wr rd h
    obtain ⟨v, hr⟩ := h.2
    rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with
      ⟨hs, _⟩ | ⟨wr', hs, hlt, h38, _⟩
    · have := h.1.trans hs; cases this
    · have := WriteSource.event.inj (h.1.trans hs); subst wr'; exact ⟨hlt, h38⟩
  have hrf_fwd : ∀ byte wr rd, g.rf byte (.event wr) rd → wr < rd := fun b w r h => (hrf_info b w r h).1
  have hrf_ge : ∀ byte wr rd, S.witness.rf byte (.event wr) rd → 38 ≤ rd := fun b w r h => (hrf_info b w r h).2
  have hfr_empty : ∀ byte rd wr, ¬ g.toByteGraph.fr byte rd wr := by
    rintro byte rd wr ⟨src, hrf, rfl, _, v, heq, hw⟩
    cases heq
    exact S.selected_of_write S.witness.rf S.witness.co S.witness.sc wr byte v hw hrf.1.symm
  have hcause_fwd : ∀ byte x y, S.witness.cause (.single S.obs) byte x y → x < y :=
    SimpleEvents.cause_forward g simple
      (S.no_release S.witness.rf S.witness.co S.witness.sc)
      (fun _ _ h => h)
      (S.po_forward S.witness.rf S.witness.co S.witness.sc)
      (fun a b h => (S.completion_info S.witness.rf S.witness.co S.witness.sc a b h).1)
      hrf_fwd S.witness.barriers S.witness.mbarriers
  have hsel_ex : ∀ rd byte, g.toByteGraph.readsByte rd byte →
      g.toByteGraph.sourceExists byte (selectedSource S.isBuggy byte) := by
    intro rd byte ⟨v, hr⟩
    rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with
      ⟨hs, _⟩ | ⟨wr, hs, _, _, hw⟩
    · rw [hs]; exact ⟨S.initial byte, rfl⟩
    · rw [hs]; exact ⟨v, hw⟩
  have hsc : g.SCStructure := by
    have noSC : ∀ id, ¬ g.isSC id := by
      rintro id ⟨ev, he, _, hk⟩
      have hp := simple id ev he; simp [SimpleEvent, hk] at hp
    refine ⟨?_, fun _ _ h => False.elim h, fun x _ _ hx _ _ => False.elim (noSC x hx)⟩
    intro id hp
    have hempty : ∀ x y : Nat, ¬ Rel.TC (fun _ _ : Nat => False) x y := by
      intro x y h; induction h with | edge h => cases h | tail _ h _ => cases h
    exact hempty id id hp
  have hmem : g.toByteGraph.MemoryAxioms g.po (S.witness.cause (.single S.obs)) := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro rd byte hr _
      exact ⟨selectedSource S.isBuggy byte, hsel_ex rd byte hr, ⟨rfl, hr⟩, fun _ hs => hs.1⟩
    · intro rd byte src v hr _ hrf
      rw [hrf.1]
      rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with
        ⟨he, hv⟩ | ⟨wr, he, _, _, hw⟩
      · rw [he]; exact hv.symm
      · rw [he]; exact hw
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rintro byte src ⟨rfl, _, _, h, _⟩; cases h
      · rintro byte x y z ⟨rfl, _, _, rfl, _⟩ ⟨h, _⟩; cases h
      · rintro byte src tgt ⟨rfl, wr, v, rfl, hw⟩; exact ⟨⟨S.initial byte, rfl⟩, ⟨v, hw⟩⟩
      · intro byte wr v hw; exact ⟨rfl, wr, v, rfl, hw⟩
    · intro byte x y vx vy hne hx hy hstrong
      exfalso
      obtain ⟨opx, _, hox, _, hms⟩ := hstrong
      obtain ⟨tx, _, rfl, _, _⟩ := S.writes_cases S.witness.rf S.witness.co S.witness.sc x byte vx hx
      obtain ⟨ty, _, rfl, _, _⟩ := S.writes_cases S.witness.rf S.witness.co S.witness.sc y byte vy hy
      rcases hms.1 with hpo | hpo | ⟨sx, _, hscx, _⟩
      · obtain ⟨t, ka, kb, h1, h2, hlt⟩ := S.po_info S.witness.rf S.witness.co S.witness.sc _ _ hpo
        have := ka.isLt; have := kb.isLt; omega
      · obtain ⟨t, ka, kb, h1, h2, hlt⟩ := S.po_info S.witness.rf S.witness.co S.witness.sc _ _ hpo
        have := ka.isLt; have := kb.isLt; omega
      · have he1 := S.thread_event_at S.witness.rf S.witness.co S.witness.sc tx ⟨7, by decide⟩
        change (S.obs.toGraph S.witness.rf S.witness.co S.witness.sc).memory? (1 + 9 * tx.val + 7) = some opx at hox
        simp only [ExecutionGraph.memory?, he1, Option.bind_some, WitnessSetup.threadEv,
          storeGlobalEvent, Event.memory?, Option.some.injEq] at hox
        subst hox; simp [MemoryAttributes.effectiveScope] at hscx
    · intro byte x y _; constructor <;> intro h <;> cases h.1
    · intro x y byte vx vy hx hy hc
      exact False.elim (S.no_store_to_store_cause S.witness.rf S.witness.co S.witness.sc
        hrf_ge (fun _ _ h => h) byte x y vx vy hx hy hc)
    · rintro rd wr byte other src _ _ ⟨v, hw⟩ _ ⟨rfl, _, _, _, _⟩ hrf
      exact False.elim (S.selected_of_write S.witness.rf S.witness.co S.witness.sc wr other v hw hrf.1.symm)
    · intro _ _ _ _ _ _ _ _ _ hco; cases hco.1
    · intro slice _ id hpath
      apply Nat.lt_irrefl id
      apply Rel.tc_of_transitive (r := fun x y : Nat => x < y) (fun {_ _ _} h k => Nat.lt_trans h k)
      apply Rel.tc_mono (s := fun x y : Nat => x < y) _ hpath
      rintro x y ⟨_, h, _⟩
      rcases h with hpo | ⟨_, byte, hc⟩
      · exact S.po_forward S.witness.rf S.witness.co S.witness.sc x y hpo
      · rcases hc with hr | hco | hf
        · exact hrf_fwd byte x y hr
        · cases hco.1
        · exact False.elim (hfr_empty byte x y hf.2)
    · intro rd wr byte _ _ hc hrf
      have h1 := hcause_fwd byte rd wr hc
      have h2 := hrf_fwd byte wr rd hrf
      omega
    · rintro wr rd byte src v hw _ _ ⟨rfl, _, _, _, _⟩ hrf
      exact False.elim (S.selected_of_write S.witness.rf S.witness.co S.witness.sc wr byte v hw hrf.1.symm)
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (SimpleEvents.no_placementRead g simple)
      faultFree := ExecutionCandidate.complete_faultFree _ S.hcomp
      ownership := S.ownership S.witness.rf S.witness.co S.witness.sc
      programPoints := S.programPoints_unique S.witness.rf S.witness.co S.witness.sc
      asyncIdentities := SimpleEvents.async_identities g simple
      asyncSlots := SimpleEvents.async_origins_unique g simple
      readsFromEndpoints := fun byte src rd h => ⟨h.2, by rw [h.1]; exact hsel_ex rd byte h.2⟩
      coherenceEndpoints := by rintro byte src tgt ⟨rfl, wr, v, rfl, hw⟩; exact ⟨⟨S.initial byte, rfl⟩, ⟨v, hw⟩⟩
      scStructure := hsc
      proxyFenceForms := fun id pt f h => by
        change g.proxyFence? id = some (pt, f) at h
        rw [SimpleEvents.no_proxyFence g simple] at h; cases h
      fullBarrierArrivals := fun id pt u h => by
        change g.barrierArrival? id = some (pt, u) at h
        rw [SimpleEvents.no_barrierArrival g simple] at h; cases h
      fullBarrierReturns := fun id pt u h => by
        change g.barrierReturn? id = some (pt, u) at h
        rw [SimpleEvents.no_barrierReturn g simple] at h; cases h
      barriers := SimpleEvents.barriers g simple geometry S.witness.barriers
      mbarriers := SimpleEvents.mbarriers g simple
      mbarrierSerialization := ExecutionGraph.empty_mbarrier_serialization _
      shuffles := S.shuffle_rules S.witness.rf S.witness.co S.witness.sc
      mma := SimpleEvents.mma g simple geometry S.witness.mma
      ldMatrix := SimpleEvents.ldMatrix g simple geometry S.witness.ldMatrix
      wgmma := SimpleEvents.wgmma g simple S.exec S.witness.wgmma S.witness.wgmmaControls
        (S.witness.cause (.single S.obs))
      bulkCompletion := SimpleEvents.bulk_completion g simple
      copyMBarrierCompletion := SimpleEvents.copy_mbarrier_completion g simple
      memory := hmem }

/-- Joint non-vacuity of `fixedKernel` (`BUG-0024`): for every valid parameter tuple `p`,
total initial memory `initial`, real inputs `x`, and machine profile, there exists a
`Complete`, `Consistent` observed execution satisfying `Post`. -/
theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory) (x : Cta → Lane → ℝ)
    (hpre : Pre p initial x) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      e.execution.Complete ∧ Consistent e ∧ Post x e.observe := by
  let orac : ThreadCoord geometry → Oracle := fun t =>
    let b : Cta := ⟨t.1.x.val, t.1.x.isLt⟩
    let l : Lane := ⟨t.2.x.val, t.2.x.isLt⟩
    witnessOracle (x b l) (x b (wOtherLane l) * x b (wOtherLane l))
  let exec : ExecutionCandidate (fixedKernel p profile initial) := ⟨orac, fun _ => 29⟩
  have hrun : ∀ b l,
      (MachineState.run fixedProgram geometry (coord b l) profile (memory p) (orac (coord b l)) 29).status = .exited ∧
      (MachineState.run fixedProgram geometry (coord b l) profile (memory p) (orac (coord b l)) 29).events =
        witnessThreadEvents p hpre.noWrap false b l (x b l) (x b (wOtherLane l) * x b (wOtherLane l)) := by
    intro b l
    have hf := fixed_run_forward p profile b l (orac (coord b l))
      hpre.noWrap hpre.strideNoWrap hpre.aligned hpre.disjoint
      (x b l) (x b (wOtherLane l) * x b (wOtherLane l))
      (by simp [orac, coord, witnessOracle]) (by simp [orac, coord, witnessOracle])
    exact ⟨hf.2.1, by simpa [fixedThreadEvents, fixedThreadEventsGen, witnessThreadEvents, shflEvent] using hf.2.2⟩
  have hcomp : exec.Complete := by
    intro t
    obtain ⟨b, l, rfl⟩ := threadCoord_cases t
    exact (hrun b l).1
  let S : WitnessSetup :=
    { prog := fixedProgram
      p := p
      profile := profile
      initial := initial
      x := x
      isBuggy := false
      val := x
      partnerSq := fun b l => x b (wOtherLane l) * x b (wOtherLane l)
      obsMem := fixedObsMem initial x
      pre := hpre
      hpartner := fun _ _ => rfl
      hloadVal := fun b l i => by
        have hbi : (Buffer.inFor b).alloc = b.val := by fin_cases b <;> rfl
        simpa [hbi] using hpre.inputBytes b l i
      hobsStore := fun b l i => by
        have hl := l.isLt; have hi : i.val < 4 := i.isLt
        have hdiv : (4 * l.val + i.val) / 4 = l.val := by omega
        have hmod : (4 * l.val + i.val) % 4 = i.val := by omega
        have hlt8 : 4 * l.val + i.val < 8 := by omega
        fin_cases b
        · change fixedObsMem initial x ⟨2, 4 * l.val + i.val⟩ = _
          simp only [fixedObsMem, hlt8, and_self, ↓reduceDIte]
          have hl' : (⟨(4 * l.val + i.val) / 4, by omega⟩ : Lane) = l := Fin.ext hdiv
          have hi' : (⟨(4 * l.val + i.val) % 4, by omega⟩ : Fin 4) = i := Fin.ext hmod
          rw [hl', hi']
        · change fixedObsMem initial x ⟨3, 4 * l.val + i.val⟩ = _
          have h32 : ¬ ((3 : Nat) = 2) := by decide
          simp only [fixedObsMem, hlt8, h32, false_and, and_self, ↓reduceDIte]
          have hl' : (⟨(4 * l.val + i.val) / 4, by omega⟩ : Lane) = l := Fin.ext hdiv
          have hi' : (⟨(4 * l.val + i.val) % 4, by omega⟩ : Fin 4) = i := Fin.ext hmod
          rw [hl', hi']
      hobsInit := fun byte hsel => by
        simp only [selectedSource, Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and] at hsel
        simp only [fixedObsMem]
        split_ifs at hsel with h20 h21 h30 h31
        all_goals try cases hsel
        split_ifs with h2 h3
        · omega
        · omega
        · rfl
      exec := exec
      hcomp := hcomp
      hev := fun b l => (hrun b l).2 }
  have hcons : Consistent S.obs := ⟨fixed_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩
  exact ⟨S.obs, hcomp, hcons, fixed_universal_correctness p initial x hpre profile S.obs hcons hcomp⟩

/-- Counterexample refuting `buggyKernel` (`BUG-0024` before PR #3926):
with `rowsPerBlock = 2` and `N = 0x80000000`, the 32-bit CTA offset `(bidx * 2) * 2^31` wraps
to `0` for CTA `1`, so CTA `1` reads CTA `0`'s zeros and writes into CTA `0`'s output buffer
while leaving CTA `1`'s output buffer (`alloc 3`) unwritten, violating `Post`. -/
theorem buggy_counterexample (profile : MachineProfile) :
    ∃ (p : Params) (initial : InitialMemory) (x : Cta → Lane → ℝ),
      Pre p initial x ∧
      ∃ e : ObservedExecution (buggyKernel p profile initial),
        e.execution.Complete ∧ Consistent e ∧ ¬ Post x e.observe := by
  let x : Cta → Lane → ℝ := fun b _ => if b.val = 0 then 0 else 1
  let initial : InitialMemory := initialFor overflowParams x (fun _ => .bits 0)
  have hpre : Pre overflowParams initial x := overflow_pre x (fun _ => .bits 0)
  let orac : ThreadCoord geometry → Oracle := fun _ => witnessOracle 0 (0 * 0)
  let exec : ExecutionCandidate (buggyKernel overflowParams profile initial) := ⟨orac, fun _ => 30⟩
  have hrun : ∀ b l,
      (MachineState.run buggyProgram geometry (coord b l) profile (memory overflowParams) (orac (coord b l)) 30).status = .exited ∧
      (MachineState.run buggyProgram geometry (coord b l) profile (memory overflowParams) (orac (coord b l)) 30).events =
        witnessThreadEvents overflowParams hpre.noWrap true b l 0 (0 * 0) := by
    intro b l
    have hb := buggy_overflow_run_forward profile b l (orac (coord b l))
      hpre.noWrap hpre.aligned hpre.disjoint 0 (0 * 0)
      (by simp [orac, witnessOracle]) (by simp [orac, witnessOracle])
    exact ⟨hb.1, by simpa [buggyOverflowThreadEvents, witnessThreadEvents] using hb.2⟩
  have hcomp : exec.Complete := by
    intro t
    obtain ⟨b, l, rfl⟩ := threadCoord_cases t
    exact (hrun b l).1
  let S : WitnessSetup :=
    { prog := buggyProgram
      p := overflowParams
      profile := profile
      initial := initial
      x := x
      isBuggy := true
      val := fun _ _ => 0
      partnerSq := fun _ _ => 0 * 0
      obsMem := buggyObsMem initial
      pre := hpre
      hpartner := fun _ _ => rfl
      hloadVal := fun _ l i => by
        simpa [Buffer.alloc, x] using hpre.inputBytes ⟨0, by decide⟩ l i
      hobsStore := fun _ l i => by
        have hl := l.isLt; have hi : i.val < 4 := i.isLt
        have hlt8 : 4 * l.val + i.val < 8 := by omega
        change buggyObsMem initial ⟨2, 4 * l.val + i.val⟩ = _
        simp only [buggyObsMem, hlt8, and_self, ↓reduceDIte]
        have hi' : (⟨(4 * l.val + i.val) % 4, by omega⟩ : Fin 4) = i := Fin.ext (by dsimp; omega)
        rw [hi']
      hobsInit := fun byte hsel => by
        simp only [selectedSource, ↓reduceIte, Bool.not_true] at hsel
        simp only [buggyObsMem]
        split_ifs at hsel with h20 h21
        all_goals try cases hsel
        split_ifs with h2
        · omega
        · rfl
      exec := exec
      hcomp := hcomp
      hev := fun b l => (hrun b l).2 }
  have hcons : Consistent S.obs := ⟨buggy_admitted overflowParams profile initial, ⟨S.witness, S.candidate_constraints⟩⟩
  refine ⟨overflowParams, initial, x, hpre, S.obs, hcomp, hcons, ?_⟩
  intro hpost
  have h30 := hpost ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
  change S.obs.observe ⟨3, 0⟩ = _ at h30
  have hlay : (memory overflowParams).layout ⟨.global 0, BitVec.ofNat 64 (overflowParams.base .out1 + 0)⟩ =
      some ⟨3, 0⟩ :=
    memory_global_buffer overflowParams hpre.noWrap hpre.disjoint .out1 0 (by decide)
  have hobsEq : S.obs.observe ⟨3, 0⟩ = .bits 0 := by
    have ho := S.obs.observe_allocated geometry.launch.device
      (BitVec.ofNat 64 (overflowParams.base .out1 + 0)) ⟨3, 0⟩ hlay
    simpa [S, WitnessSetup.obs, buggyObsMem, initial, initialFor] using ho
  rw [hobsEq] at h30
  have hnz : rmsNormVal (x ⟨1, by decide⟩ ⟨0, by decide⟩) (x ⟨1, by decide⟩ ⟨1, by decide⟩)
      (x ⟨1, by decide⟩ ⟨0, by decide⟩) ≠ 0 := by
    simp only [rmsNormVal, x, ↓reduceIte, one_ne_zero]
    positivity
  simp [realBytes] at h30
  exact hnz h30

#print axioms fixed_joint_nonvacuity
#print axioms buggy_counterexample

end Cutlass.Bug0024RmsNormOffset
