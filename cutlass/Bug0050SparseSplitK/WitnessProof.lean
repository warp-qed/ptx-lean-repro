import cutlass.Bug0050SparseSplitK.CorrectnessProof

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Parameterized 2-CTA Atomic RMW Witness Setup (`fixed` and `buggy`) -/

def resultMemory (initial : InitialMemory) (finalC : Word32) : InitialMemory :=
  fun byte =>
    if h : byte.allocation = 3 ∧ byte.offset < 4 then
      integerBytes 4 finalC ⟨byte.offset, h.2⟩
    else initial byte

private def witnessOracle (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32)
    (eIdx : Tid → Fin 16) (oldC : Tid → Word32) (k : Tid) : Oracle :=
  let m := E (eIdx k)
  fun q =>
    match q with
    | 0 => .scalar (.bits 32 m)
    | 1 => .scalar (.bits 32 (A ⟨2 * k.val, by omega⟩))
    | 2 => .scalar (.bits 32 (A ⟨2 * k.val + 1, by omega⟩))
    | 3 => .scalar (.bits 32 (B ⟨4 * k.val + (sel0 m).val, by have := (sel0 m).isLt; omega⟩))
    | 4 => .scalar (.bits 32 (B ⟨4 * k.val + (sel1 m).val, by have := (sel1 m).isLt; omega⟩))
    | _ => .scalar (.bits 32 (oldC k))

private structure WitnessSetup where
  eShift : Word32
  hShift : eShift.toNat ≤ 32
  heIdx : ∀ k : Tid, eIndex eShift k < 16
  p : Params
  profile : MachineProfile
  initial : InitialMemory
  A : Fin 4 → Word32
  B : Fin 8 → Word32
  E : Fin 16 → Word32
  cInit : Word32
  pre : Pre p initial A B E cInit

private def WitnessSetup.eFin (S : WitnessSetup) (k : Tid) : Fin 16 :=
  ⟨eIndex S.eShift k, S.heIdx k⟩

private def WitnessSetup.part (S : WitnessSetup) (k : Tid) : Word32 :=
  slicePartial S.A S.B (S.E (S.eFin k)) k

private def WitnessSetup.oldC (S : WitnessSetup) (k : Tid) : Word32 :=
  if k = 0 then S.cInit else S.cInit + S.part 0

private def WitnessSetup.finalC (S : WitnessSetup) : Word32 :=
  S.cInit + S.part 0 + S.part 1

private def WitnessSetup.kernel (S : WitnessSetup) : KernelLaunch :=
  ⟨sparseProgram S.eShift, geometry, S.profile, memory S.p, S.initial⟩

private def WitnessSetup.exec (S : WitnessSetup) : ExecutionCandidate S.kernel :=
  ⟨fun c => witnessOracle S.A S.B S.E S.eFin S.oldC ⟨c.block.z.val, c.block.z.isLt⟩, fun _ => 36⟩

private def WitnessSetup.obs (S : WitnessSetup) : ObservedExecution S.kernel :=
  ⟨S.exec, observationDomain S.p S.pre.noWrap S.pre.disjoint, resultMemory S.initial S.finalC⟩

private def WitnessSetup.ctaEvents (S : WitnessSetup) (k : Tid) : List (Event SymbolicByte) :=
  let m := S.E (S.eFin k)
  threadEvents S.p S.eShift k (S.heIdx k) S.pre.noWrap m
    (S.A ⟨2 * k.val, by omega⟩) (S.A ⟨2 * k.val + 1, by omega⟩)
    (S.B ⟨4 * k.val + (sel0 m).val, by have := (sel0 m).isLt; omega⟩)
    (S.B ⟨4 * k.val + (sel1 m).val, by have := (sel1 m).isLt; omega⟩)
    (S.oldC k)

private theorem WitnessSetup.exec_complete (S : WitnessSetup) : S.exec.Complete := by
  intro c
  have hc := threadCoord_eq c
  rw [hc]
  let k : Tid := ⟨c.block.z.val, c.block.z.isLt⟩
  have hrun := sparse_run_forward S.eShift S.hShift S.p S.pre.gemmK S.pre.noWrap S.pre.aligned S.pre.disjoint
    S.profile k (S.heIdx k) (witnessOracle S.A S.B S.E S.eFin S.oldC k)
    (S.E (S.eFin k))
    (S.A ⟨2 * k.val, by omega⟩) (S.A ⟨2 * k.val + 1, by omega⟩)
    (S.B ⟨4 * k.val + (sel0 (S.E (S.eFin k))).val, by have := (sel0 (S.E (S.eFin k))).isLt; omega⟩)
    (S.B ⟨4 * k.val + (sel1 (S.E (S.eFin k))).val, by have := (sel1 (S.E (S.eFin k))).isLt; omega⟩)
    (S.oldC k) rfl rfl rfl rfl rfl rfl
  exact hrun.1

private theorem WitnessSetup.exec_events (S : WitnessSetup) :
    S.exec.events = S.ctaEvents 0 ++ S.ctaEvents 1 := by
  have hrun := fun k : Tid =>
    sparse_run_forward S.eShift S.hShift S.p S.pre.gemmK S.pre.noWrap S.pre.aligned S.pre.disjoint
      S.profile k (S.heIdx k) (witnessOracle S.A S.B S.E S.eFin S.oldC k)
      (S.E (S.eFin k))
      (S.A ⟨2 * k.val, by omega⟩) (S.A ⟨2 * k.val + 1, by omega⟩)
      (S.B ⟨4 * k.val + (sel0 (S.E (S.eFin k))).val, by have := (sel0 (S.E (S.eFin k))).isLt; omega⟩)
      (S.B ⟨4 * k.val + (sel1 (S.E (S.eFin k))).val, by have := (sel1 (S.E (S.eFin k))).isLt; omega⟩)
      (S.oldC k) rfl rfl rfl rfl rfl rfl
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents, ExecutionCandidate.finalState,
    WitnessSetup.exec, WitnessSetup.kernel, geometry_threadCoords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (MachineState.run (sparseProgram S.eShift) geometry (coord 0) S.profile (memory S.p)
      (witnessOracle S.A S.B S.E S.eFin S.oldC 0) 36).events ++
    (MachineState.run (sparseProgram S.eShift) geometry (coord 1) S.profile (memory S.p)
      (witnessOracle S.A S.B S.E S.eFin S.oldC 1) 36).events = _
  rw [(hrun 0).2, (hrun 1).2]
  rfl

private def WitnessSetup.pfx (S : WitnessSetup) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
  S.ctaEvents 0 ++ S.ctaEvents 1 ++
  [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]

private theorem WitnessSetup.pfx_len (S : WitnessSetup) : S.pfx.length = 28 := by
  simp [WitnessSetup.pfx, WitnessSetup.ctaEvents, threadEvents]

private theorem WitnessSetup.obs_events (S : WitnessSetup) :
    S.obs.events =
      S.pfx ++ (observationSites S.p).map (fun site =>
        observerEvent geometry.launch site (resultMemory S.initial S.finalC site.physical)) := by
  simp only [WitnessSetup.obs, WitnessSetup.pfx, ObservedExecution.events,
    ObservedExecution.observerEvents, observationDomain, List.append_assoc,
    List.cons_append, List.nil_append]
  rw [S.exec_events, List.append_assoc]
  rfl

/-! ### Explicit Rank-Based `co` and `rf` Witness -/

private def sourceRank (byte : PhysicalByte) (source : WriteSource) (r : Nat) : Prop :=
  (source = .initial ∧ r = 0) ∨
  (byte.allocation = 3 ∧ byte.offset < 4 ∧ source = .event 12 ∧ r = 1) ∨
  (byte.allocation = 3 ∧ byte.offset < 4 ∧ source = .event 25 ∧ r = 2)

private def witnessCo (byte : PhysicalByte) (left right : WriteSource) : Prop :=
  ∃ rl rr, sourceRank byte left rl ∧ sourceRank byte right rr ∧ rl < rr

private def selectedSource (byte : PhysicalByte) (read : Nat) : WriteSource :=
  if byte.allocation = 3 then
    if read = 12 then .initial
    else if read = 25 then .event 12
    else .event 25
  else .initial

private noncomputable def WitnessSetup.witness (S : WitnessSetup) : ConsistencyWitness :=
  let base := S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
  { rf := fun byte source read => source = selectedSource byte read ∧ base.toByteGraph.readsByte read byte
    co := witnessCo
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := ExecutionGraph.emptyMBarrierMatching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

/-! ### Event Partition & Per-Event Structural Lemmas -/

private theorem WitnessSetup.event_partition (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    (id < 28 ∧ S.pfx[id]? = some ev) ∨
    (28 ≤ id ∧ ∃ site ∈ observationSites S.p,
      ev = observerEvent geometry.launch site (resultMemory S.initial S.finalC site.physical)) := by
  have he' : S.obs.events[id]? = some ev := he
  by_cases hi : id < 28
  · left
    refine ⟨hi, ?_⟩
    rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; exact hi)] at he'
    exact he'
  · right
    refine ⟨by omega, ?_⟩
    rw [S.obs_events, List.getElem?_append_right (by rw [S.pfx_len]; omega)] at he'
    have hmem : ev ∈ (observationSites S.p).map (fun site =>
        observerEvent geometry.launch site (resultMemory S.initial S.finalC site.physical)) :=
      List.mem_of_getElem? he'
    obtain ⟨site, hs, rfl⟩ := List.mem_map.mp hmem
    exact ⟨site, hs, rfl⟩

private def pfxThread (id : Nat) : Tid := if id ≤ 13 then 0 else 1

private def pfxInst (id : Nat) : Nat :=
  let off := if id ≤ 13 then id - 1 else id - 14
  match off with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | 6 => 14
  | 7 => 21
  | 8 => 22
  | 9 => 27
  | 10 => 31
  | 11 => 35
  | _ => 36

private def WitnessSetup.pfxEvent (S : WitnessSetup) (id : Nat) : Event SymbolicByte :=
  match id with
  | 0 => ⟨.boundary geometry.launch, .boundary .kernelStart⟩
  | 1 => startEvent 0
  | 2 => param64Event S.p 0 ⟨0, by decide⟩
  | 3 => param64Event S.p 0 ⟨1, by decide⟩
  | 4 => param64Event S.p 0 ⟨2, by decide⟩
  | 5 => param64Event S.p 0 ⟨3, by decide⟩
  | 6 => param32Event S.p 0
  | 7 => loadGlobalU32Event S.p 0 .inE (eIndex S.eShift 0) (by have := S.pre.noWrap .inE; have := S.heIdx 0; simp [Buffer.bytes] at *; omega) 14 (S.E (S.eFin 0))
  | 8 => loadGlobalU32Event S.p 0 .inA 0 (by have := S.pre.noWrap .inA; simp [Buffer.bytes] at *; omega) 21 (S.A ⟨0, by decide⟩)
  | 9 => loadGlobalU32Event S.p 0 .inA 1 (by have := S.pre.noWrap .inA; simp [Buffer.bytes] at *; omega) 22 (S.A ⟨1, by decide⟩)
  | 10 => loadGlobalU32Event S.p 0 .inB (sel0 (S.E (S.eFin 0))).val (by have := S.pre.noWrap .inB; have := (sel0 (S.E (S.eFin 0))).isLt; simp [Buffer.bytes] at *; omega) 27 (S.B ⟨(sel0 (S.E (S.eFin 0))).val, by have := (sel0 (S.E (S.eFin 0))).isLt; omega⟩)
  | 11 => loadGlobalU32Event S.p 0 .inB (sel1 (S.E (S.eFin 0))).val (by have := S.pre.noWrap .inB; have := (sel1 (S.E (S.eFin 0))).isLt; simp [Buffer.bytes] at *; omega) 31 (S.B ⟨(sel1 (S.E (S.eFin 0))).val, by have := (sel1 (S.E (S.eFin 0))).isLt; omega⟩)
  | 12 => atomicCEvent S.p 0 (by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega) S.cInit (S.part 0)
  | 13 => exitEvent 0
  | 14 => startEvent 1
  | 15 => param64Event S.p 1 ⟨0, by decide⟩
  | 16 => param64Event S.p 1 ⟨1, by decide⟩
  | 17 => param64Event S.p 1 ⟨2, by decide⟩
  | 18 => param64Event S.p 1 ⟨3, by decide⟩
  | 19 => param32Event S.p 1
  | 20 => loadGlobalU32Event S.p 1 .inE (eIndex S.eShift 1) (by have := S.pre.noWrap .inE; have := S.heIdx 1; simp [Buffer.bytes] at *; omega) 14 (S.E (S.eFin 1))
  | 21 => loadGlobalU32Event S.p 1 .inA 2 (by have := S.pre.noWrap .inA; simp [Buffer.bytes] at *; omega) 21 (S.A ⟨2, by decide⟩)
  | 22 => loadGlobalU32Event S.p 1 .inA 3 (by have := S.pre.noWrap .inA; simp [Buffer.bytes] at *; omega) 22 (S.A ⟨3, by decide⟩)
  | 23 => loadGlobalU32Event S.p 1 .inB (4 + (sel0 (S.E (S.eFin 1))).val) (by have := S.pre.noWrap .inB; have := (sel0 (S.E (S.eFin 1))).isLt; simp [Buffer.bytes] at *; omega) 27 (S.B ⟨4 + (sel0 (S.E (S.eFin 1))).val, by have := (sel0 (S.E (S.eFin 1))).isLt; omega⟩)
  | 24 => loadGlobalU32Event S.p 1 .inB (4 + (sel1 (S.E (S.eFin 1))).val) (by have := S.pre.noWrap .inB; have := (sel1 (S.E (S.eFin 1))).isLt; simp [Buffer.bytes] at *; omega) 31 (S.B ⟨4 + (sel1 (S.E (S.eFin 1))).val, by have := (sel1 (S.E (S.eFin 1))).isLt; omega⟩)
  | 25 => atomicCEvent S.p 1 (by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega) (S.cInit + S.part 0) (S.part 1)
  | 26 => exitEvent 1
  | _ => ⟨.boundary geometry.launch, .boundary .kernelEnd⟩

private theorem WitnessSetup.pfx_getElem? (S : WitnessSetup) (id : Nat) (h1 : id < 28) :
    S.pfx[id]? = some (S.pfxEvent id) := by
  have hid : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
      id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨ id = 19 ∨
      id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
  rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [WitnessSetup.pfx, WitnessSetup.ctaEvents, threadEvents, WitnessSetup.pfxEvent,
      WitnessSetup.oldC, WitnessSetup.part, slicePartial, WitnessSetup.eFin]

private theorem WitnessSetup.pfx_cases (S : WitnessSetup) (id : Nat) (ev : Event SymbolicByte)
    (h1 : id < 28) (hp : S.pfx[id]? = some ev) :
    ev = S.pfxEvent id ∧
    ((id = 0) ∨ (id = 27) ∨
      (1 ≤ id ∧ id ≤ 26 ∧ ev.programPoint = some ⟨thread (pfxThread id), pfxInst id, 0, 0⟩)) := by
  rw [S.pfx_getElem? id h1] at hp
  injection hp with hp; subst hp
  refine ⟨rfl, ?_⟩
  have hid : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
      id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨ id = 19 ∨
      id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
  rcases hid with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨by omega, by omega,
        by simp [WitnessSetup.pfxEvent, pfxThread, pfxInst, startEvent, param64Event, param32Event,
            loadGlobalU32Event, atomicCEvent, exitEvent, Event.programPoint, EventOrigin.programPoint]⟩)

private theorem WitnessSetup.event_12 (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).event? 12 =
      some (atomicCEvent S.p 0 (by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega) S.cInit (S.part 0)) := by
  change S.obs.events[12]? = _
  rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; omega)]
  simp [WitnessSetup.pfx, WitnessSetup.ctaEvents, threadEvents, WitnessSetup.oldC, WitnessSetup.part,
    slicePartial, WitnessSetup.eFin]

private theorem WitnessSetup.event_25 (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).event? 25 =
      some (atomicCEvent S.p 1 (by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega) (S.cInit + S.part 0) (S.part 1)) := by
  change S.obs.events[25]? = _
  rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; omega)]
  simp [WitnessSetup.pfx, WitnessSetup.ctaEvents, threadEvents, WitnessSetup.oldC, WitnessSetup.part,
    slicePartial, WitnessSetup.eFin]

private theorem WitnessSetup.plain (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).PlainEvents := by
  intro id ev he
  rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨_, _, _, rfl⟩
  · obtain ⟨rfl, _⟩ := S.pfx_cases id ev h28 hp
    have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
      id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨
      id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [WitnessSetup.pfxEvent, PlainEvent, startEvent, param64Event, param32Event,
      loadGlobalU32Event, atomicCEvent, exitEvent]
  · simp [PlainEvent, observerEvent]

private theorem WitnessSetup.write_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.obs.toGraph rf co sc).toByteGraph.writes id byte v) :
    ∃ i : Fin 4, byte = ⟨3, i.val⟩ ∧
      ((id = 12 ∧ v = integerBytes 4 (S.cInit + S.part 0) i) ∨
       (id = 25 ∧ v = integerBytes 4 S.finalC i)) := by
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨rfl, _⟩ := S.pfx_cases id ev h28 hp
      have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
        id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨
        id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp [WitnessSetup.pfxEvent, startEvent, param64Event, param32Event, loadGlobalU32Event,
          atomicCEvent, exitEvent, Event.memory?] at hm
        try (subst hm; cases hwr)
      · have hph' : (globalU32Access S.p .outC 0 _ (S.cInit + S.part 0)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .outC 0 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, hb, hv⟩ := hph'
        exact ⟨i, by simpa [Buffer.alloc] using hb, Or.inl ⟨rfl, hv⟩⟩
      · have hph' : (globalU32Access S.p .outC 0 _ (S.cInit + S.part 0 + S.part 1)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .outC 0 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, hb, hv⟩ := hph'
        exact ⟨i, by simpa [Buffer.alloc] using hb, Or.inr ⟨rfl, hv⟩⟩
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem WitnessSetup.writes_12 (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (i : Fin 4) :
    (S.obs.toGraph rf co sc).toByteGraph.writes 12 ⟨3, i.val⟩ (integerBytes 4 (S.cInit + S.part 0) i) := by
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, S.event_12, atomicCEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (globalU32Access S.p .outC 0 _ (S.cInit + S.part 0)).atPhysical (memory S.p).layout ⟨3, i.val⟩ _
  rw [globalU32_atPhysical_iff S.p .outC 0 (by decide) S.pre.noWrap S.pre.disjoint]
  exact ⟨i, by simp [Buffer.alloc], rfl⟩

private theorem WitnessSetup.writes_25 (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (i : Fin 4) :
    (S.obs.toGraph rf co sc).toByteGraph.writes 25 ⟨3, i.val⟩ (integerBytes 4 S.finalC i) := by
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, S.event_25, atomicCEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (globalU32Access S.p .outC 0 _ (S.cInit + S.part 0 + S.part 1)).atPhysical (memory S.p).layout ⟨3, i.val⟩ _
  rw [globalU32_atPhysical_iff S.p .outC 0 (by decide) S.pre.noWrap S.pre.disjoint]
  exact ⟨i, by simp [Buffer.alloc], rfl⟩

private theorem WitnessSetup.read_values (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : (S.obs.toGraph rf co sc).toByteGraph.reads id byte v) :
    (selectedSource byte id = .initial ∧ S.initial byte = v) ∨
    (∃ w, selectedSource byte id = .event w ∧ w < id ∧
      (S.obs.toGraph rf co sc).toByteGraph.writes w byte v) := by
  obtain ⟨op, hop, acc, hrd, hph⟩ := hr
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨hge28, site, hs, rfl⟩
    · obtain ⟨rfl, _⟩ := S.pfx_cases id ev h28 hp
      have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
        id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨
        id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp [WitnessSetup.pfxEvent, startEvent, param64Event, param32Event, loadGlobalU32Event,
          atomicCEvent, exitEvent, Event.memory?] at hm
        try (subst hm; cases hrd)
      -- 4 param64 (CTA 0)
      · have hph' : (param64Access S.p ⟨0, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, i.isLt] using S.pre.parameterBytes ⟨i.val, by omega⟩⟩
      · have hph' : (param64Access S.p ⟨1, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, show ¬(8 + i.val < 8) by omega, show 8 + i.val < 16 by omega] using S.pre.parameterBytes ⟨8 + i.val, by omega⟩⟩
      · have hph' : (param64Access S.p ⟨2, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, show ¬(16 + i.val < 8) by omega, show ¬(16 + i.val < 16) by omega, show 16 + i.val < 24 by omega] using S.pre.parameterBytes ⟨16 + i.val, by omega⟩⟩
      · have hph' : (param64Access S.p ⟨3, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, show ¬(24 + i.val < 8) by omega, show ¬(24 + i.val < 16) by omega, show ¬(24 + i.val < 24) by omega, show 24 + i.val < 32 by omega] using S.pre.parameterBytes ⟨24 + i.val, by omega⟩⟩
      -- param32 (CTA 0)
      · have hph' : (param32Access S.p).atPhysical (memory S.p).layout byte v := hph
        rw [param32_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, show ¬(32 + i.val < 8) by omega, show ¬(32 + i.val < 16) by omega, show ¬(32 + i.val < 24) by omega, show ¬(32 + i.val < 32) by omega] using S.pre.parameterBytes ⟨32 + i.val, by omega⟩⟩
      -- E, A0, A1, B0, B1, C (CTA 0)
      · have hph' : (globalU32Access S.p .inE (eIndex S.eShift 0) _ (S.E (S.eFin 0))).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inE (eIndex S.eShift 0) (by have := S.heIdx 0; simp [Buffer.bytes]; omega) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputE (S.eFin 0) i⟩
      · have hph' : (globalU32Access S.p .inA 0 _ (S.A ⟨0, by decide⟩)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inA 0 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputA ⟨0, by decide⟩ i⟩
      · have hph' : (globalU32Access S.p .inA 1 _ (S.A ⟨1, by decide⟩)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inA 1 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputA ⟨1, by decide⟩ i⟩
      · have hph' : (globalU32Access S.p .inB (sel0 (S.E (S.eFin 0))).val _ _).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inB (sel0 (S.E (S.eFin 0))).val (by have := (sel0 (S.E (S.eFin 0))).isLt; simp [Buffer.bytes]; omega) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputB ⟨(sel0 (S.E (S.eFin 0))).val, by have := (sel0 (S.E (S.eFin 0))).isLt; omega⟩ i⟩
      · have hph' : (globalU32Access S.p .inB (sel1 (S.E (S.eFin 0))).val _ _).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inB (sel1 (S.E (S.eFin 0))).val (by have := (sel1 (S.E (S.eFin 0))).isLt; simp [Buffer.bytes]; omega) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputB ⟨(sel1 (S.E (S.eFin 0))).val, by have := (sel1 (S.E (S.eFin 0))).isLt; omega⟩ i⟩
      · have hph' : (globalU32Access S.p .outC 0 _ S.cInit).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .outC 0 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], by simpa [Buffer.alloc] using S.pre.inputC i⟩
      -- 4 param64 (CTA 1)
      · have hph' : (param64Access S.p ⟨0, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, i.isLt] using S.pre.parameterBytes ⟨i.val, by omega⟩⟩
      · have hph' : (param64Access S.p ⟨1, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, show ¬(8 + i.val < 8) by omega, show 8 + i.val < 16 by omega] using S.pre.parameterBytes ⟨8 + i.val, by omega⟩⟩
      · have hph' : (param64Access S.p ⟨2, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, show ¬(16 + i.val < 8) by omega, show ¬(16 + i.val < 16) by omega, show 16 + i.val < 24 by omega] using S.pre.parameterBytes ⟨16 + i.val, by omega⟩⟩
      · have hph' : (param64Access S.p ⟨3, by decide⟩).atPhysical (memory S.p).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, param64Value, show ¬(24 + i.val < 8) by omega, show ¬(24 + i.val < 16) by omega, show ¬(24 + i.val < 24) by omega, show 24 + i.val < 32 by omega] using S.pre.parameterBytes ⟨24 + i.val, by omega⟩⟩
      -- param32 (CTA 1)
      · have hph' : (param32Access S.p).atPhysical (memory S.p).layout byte v := hph
        rw [param32_atPhysical_iff] at hph'; obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource], by simpa [parameterByte, show ¬(32 + i.val < 8) by omega, show ¬(32 + i.val < 16) by omega, show ¬(32 + i.val < 24) by omega, show ¬(32 + i.val < 32) by omega] using S.pre.parameterBytes ⟨32 + i.val, by omega⟩⟩
      -- E, A2, A3, B4+sel0, B4+sel1, C (CTA 1)
      · have hph' : (globalU32Access S.p .inE (eIndex S.eShift 1) _ (S.E (S.eFin 1))).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inE (eIndex S.eShift 1) (by have := S.heIdx 1; simp [Buffer.bytes]; omega) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputE (S.eFin 1) i⟩
      · have hph' : (globalU32Access S.p .inA 2 _ (S.A ⟨2, by decide⟩)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inA 2 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputA ⟨2, by decide⟩ i⟩
      · have hph' : (globalU32Access S.p .inA 3 _ (S.A ⟨3, by decide⟩)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inA 3 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputA ⟨3, by decide⟩ i⟩
      · have hph' : (globalU32Access S.p .inB (4 + (sel0 (S.E (S.eFin 1))).val) _ _).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inB (4 + (sel0 (S.E (S.eFin 1))).val) (by have := (sel0 (S.E (S.eFin 1))).isLt; simp [Buffer.bytes]; omega) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputB ⟨4 + (sel0 (S.E (S.eFin 1))).val, by have := (sel0 (S.E (S.eFin 1))).isLt; omega⟩ i⟩
      · have hph' : (globalU32Access S.p .inB (4 + (sel1 (S.E (S.eFin 1))).val) _ _).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .inB (4 + (sel1 (S.E (S.eFin 1))).val) (by have := (sel1 (S.E (S.eFin 1))).isLt; simp [Buffer.bytes]; omega) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputB ⟨4 + (sel1 (S.E (S.eFin 1))).val, by have := (sel1 (S.E (S.eFin 1))).isLt; omega⟩ i⟩
      · have hph' : (globalU32Access S.p .outC 0 _ (S.cInit + S.part 0)).atPhysical (memory S.p).layout byte v := hph
        rw [globalU32_atPhysical_iff S.p .outC 0 (by decide) S.pre.noWrap S.pre.disjoint] at hph'
        obtain ⟨i, rfl, rfl⟩ := hph'
        exact Or.inr ⟨12, by simp [selectedSource, Buffer.alloc], by omega, by simpa [Buffer.alloc] using S.writes_12 rf co sc i⟩
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hrd
      have hres := (observationDomain S.p S.pre.noWrap S.pre.disjoint).resolved site hs
      obtain ⟨rfl, rfl⟩ := observer_access_physical_unique (memory S.p).layout site
        (resultMemory S.initial S.finalC site.physical) byte v hres hph
      by_cases h3 : site.physical.allocation = 3 ∧ site.physical.offset < 4
      · refine Or.inr ⟨25, by simp [selectedSource, h3.1, show id ≠ 12 by omega, show id ≠ 25 by omega],
          by omega, ?_⟩
        have hpeq : site.physical = ⟨3, site.physical.offset⟩ := by
          cases hp : site.physical; simp only [PhysicalByte.mk.injEq]; exact ⟨by simpa [hp] using h3.1, trivial⟩
        rw [hpeq]
        simpa [resultMemory, h3.1, h3.2] using S.writes_25 rf co sc ⟨site.physical.offset, h3.2⟩
      · have hnot3 : site.physical.allocation ≠ 3 := by
          intro h3a
          simp only [observationSites, bufferSites, List.mem_append, List.mem_map] at hs
          rcases hs with (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩)
          · simp [Buffer.alloc] at h3a
          · simp [Buffer.alloc] at h3a
          · simp [Buffer.alloc] at h3a
          · exact h3 ⟨rfl, i.isLt⟩
        exact Or.inl ⟨by simp [selectedSource, hnot3], by simp [resultMemory, hnot3]⟩

/-! ### All 22 `CandidateConstraints` for `WitnessSetup` -/

private theorem pfxInst_strictMono {x y : Nat} (hx1 : 1 ≤ x) (hx26 : x ≤ 26)
    (hy1 : 1 ≤ y) (hy26 : y ≤ 26)
    (hsame : (x ≤ 13 ∧ y ≤ 13) ∨ (14 ≤ x ∧ 14 ≤ y)) (hxy : x < y) :
    pfxInst x < pfxInst y := by
  have hlo : ∀ a b : Fin 13, a.val < b.val → pfxInst (a.val + 1) < pfxInst (b.val + 1) := by decide
  have hhi : ∀ a b : Fin 13, a.val < b.val → pfxInst (a.val + 14) < pfxInst (b.val + 14) := by decide
  rcases hsame with ⟨hx13, hy13⟩ | ⟨hx14, hy14⟩
  · simpa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega] using
      hlo ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ (by dsimp; omega)
  · simpa [show x - 14 + 14 = x by omega, show y - 14 + 14 = y by omega] using
      hhi ⟨x - 14, by omega⟩ ⟨y - 14, by omega⟩ (by dsimp; omega)

private theorem WitnessSetup.programPoint_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (pt : ProgramPoint) (h : (S.obs.toGraph rf co sc).programPoint id = some pt) :
    1 ≤ id ∧ id ≤ 26 ∧ pt = ⟨thread (pfxThread id), pfxInst id, 0, 0⟩ := by
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.programPoint, he] at h
  | some ev =>
    have hp' : ev.programPoint = some pt := by simpa [ExecutionGraph.programPoint, he] using h
    rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨rfl, hcases⟩ := S.pfx_cases id ev h28 hp
      rcases hcases with rfl | rfl | ⟨h1, h26, hpp⟩
      · simp [WitnessSetup.pfxEvent, Event.programPoint, EventOrigin.programPoint] at hp'
      · simp [WitnessSetup.pfxEvent, Event.programPoint, EventOrigin.programPoint] at hp'
      · exact ⟨h1, h26, Option.some.inj (hp'.symm.trans hpp)⟩
    · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hp'

private theorem WitnessSetup.po_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : (S.obs.toGraph rf co sc).po x y) : x < y := by
  obtain ⟨px, py, hx, hy, hth, hord⟩ := h
  obtain ⟨hx1, hx26, rfl⟩ := S.programPoint_cases rf co sc x px hx
  obtain ⟨hy1, hy26, rfl⟩ := S.programPoint_cases rf co sc y py hy
  have hteq : pfxThread x = pfxThread y := thread_injective hth
  have hlt : pfxInst x < pfxInst y := by rcases hord with h | ⟨_, h | ⟨_, h⟩⟩ <;> omega
  have hsame : (x ≤ 13 ∧ y ≤ 13) ∨ (14 ≤ x ∧ 14 ≤ y) := by
    unfold pfxThread at hteq; split_ifs at hteq <;> first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩ | cases hteq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact False.elim (Nat.lt_irrefl _ hlt)
  · have := pfxInst_strictMono hy1 hy26 hx1 hx26 (by rcases hsame with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inl ⟨b, a⟩; exact Or.inr ⟨b, a⟩]) hyx
    omega

private theorem WitnessSetup.programPoints_unique (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).uniqueProgramPoints := by
  intro x y pt hx hy
  obtain ⟨hx1, hx26, hpx⟩ := S.programPoint_cases rf co sc x pt hx
  obtain ⟨hy1, hy26, hpy⟩ := S.programPoint_cases rf co sc y pt hy
  have heq := hpx.symm.trans hpy
  have hth : pfxThread x = pfxThread y := thread_injective (by injection heq)
  have hinst : pfxInst x = pfxInst y := by injection heq
  have hsame : (x ≤ 13 ∧ y ≤ 13) ∨ (14 ≤ x ∧ 14 ≤ y) := by
    unfold pfxThread at hth; split_ifs at hth <;> first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩ | cases hth
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have := pfxInst_strictMono hx1 hx26 hy1 hy26 hsame hxy; omega
  · rfl
  · have := pfxInst_strictMono hy1 hy26 hx1 hx26 (by rcases hsame with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact Or.inl ⟨b, a⟩; exact Or.inr ⟨b, a⟩]) hyx; omega

private theorem WitnessSetup.completion_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : (S.obs.toGraph rf co sc).completionSW x y) : x < y := by
  have hev_id : ∀ id ev, (S.obs.toGraph rf co sc).event? id = some ev →
      (ev.kind = .threadExit → id = 13 ∨ id = 26) ∧
      (ev.kind = .boundary .kernelEnd → id = 27) ∧
      (ev.kind = .boundary .kernelStart → id = 0) ∧
      (ev.kind = .threadStart → id = 1 ∨ id = 14) ∧
      (∀ l a', ev.origin = .observer l a' → 28 ≤ id) := by
    intro id ev he
    rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨hge, _, _, rfl⟩
    · obtain ⟨rfl, _⟩ := S.pfx_cases id ev h28 hp
      have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
        id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨
        id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [WitnessSetup.pfxEvent, startEvent, param64Event, param32Event,
        loadGlobalU32Event, atomicCEvent, exitEvent]
    · simp [observerEvent, hge]
  rcases h with
    ⟨ex, ey, _, _, hx, hy, _, hkx, _, hky, _⟩ |
    ⟨ex, ey, _, _, hx, hy, _, hkx, hox, _⟩ |
    ⟨ex, ey, _, _, hx, hy, _, hkx, _, hky, _⟩ |
    ⟨ex, _, _, _, _, _, _, hx, _, hasync, _, _, _⟩
  · have h1 := (hev_id x ex hx).1 hkx
    have h2 := (hev_id y ey hy).2.1 hky
    omega
  · have h1 := (hev_id x ex hx).2.1 hkx
    have h2 := (hev_id y ey hy).2.2.2.2 _ _ hox
    omega
  · have h1 := (hev_id x ex hx).2.2.1 hkx
    have h2 := (hev_id y ey hy).2.2.2.1 hky
    omega
  · have hp := S.plain rf co sc x ex hx
    simp [PlainEvent, hasync] at hp

private theorem WitnessSetup.no_release (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte) (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    ev.hasRelease = false := by
  rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨_, _, _, rfl⟩
  · obtain ⟨rfl, _⟩ := S.pfx_cases id ev h28 hp
    have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
      id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨
      id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [WitnessSetup.pfxEvent, Event.hasRelease, startEvent,
      param64Event, param32Event, loadGlobalU32Event, atomicCEvent, exitEvent]
  · simp [Event.hasRelease, observerEvent]

private theorem WitnessSetup.ownership (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).eventOwnership := by
  intro id ev he
  rcases S.event_partition rf co sc id ev he with ⟨h28, hp⟩ | ⟨_, _, _, rfl⟩
  · obtain ⟨rfl, _⟩ := S.pfx_cases id ev h28 hp
    have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨ id = 8 ∨ id = 9 ∨
      id = 10 ∨ id = 11 ∨ id = 12 ∨ id = 13 ∨ id = 14 ∨ id = 15 ∨ id = 16 ∨ id = 17 ∨ id = 18 ∨
      id = 19 ∨ id = 20 ∨ id = 21 ∨ id = 22 ∨ id = 23 ∨ id = 24 ∨ id = 25 ∨ id = 26 ∨ id = 27 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [WitnessSetup.pfxEvent, Event.ownershipOK, Event.memory?, EventOrigin.participant,
      startEvent, param64Event, param32Event, loadGlobalU32Event, atomicCEvent, exitEvent]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

private theorem WitnessSetup.candidate_constraints (S : WitnessSetup) :
    CandidateConstraints (.single S.obs) S.witness := by
  let g := S.witness.graph (.single S.obs)
  have plain := S.plain S.witness.rf S.witness.co S.witness.sc
  have hpo_fwd := S.po_forward S.witness.rf S.witness.co S.witness.sc
  have hpp_unique := S.programPoints_unique S.witness.rf S.witness.co S.witness.sc
  have hcomp_fwd := S.completion_forward S.witness.rf S.witness.co S.witness.sc
  have hno_rel := S.no_release S.witness.rf S.witness.co S.witness.sc
  have hown := S.ownership S.witness.rf S.witness.co S.witness.sc
  have hrank_uniq : ∀ byte s r1 r2, sourceRank byte s r1 → sourceRank byte s r2 → r1 = r2 := by
    intro byte s r1 r2 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
      rcases h2 with ⟨h, rfl⟩ | ⟨_, _, h, rfl⟩ | ⟨_, _, h, rfl⟩ <;> first | rfl | cases h
  have hrank_src : ∀ byte s r, sourceRank byte s r → g.toByteGraph.sourceExists byte s := by
    intro byte s r hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨ha, ho, rfl, rfl⟩ | ⟨ha, ho, rfl, rfl⟩
    · exact ⟨S.initial byte, rfl⟩
    · have hpeq : byte = ⟨3, byte.offset⟩ := by cases byte; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, trivial⟩
      rw [hpeq]; exact ⟨_, S.writes_12 S.witness.rf S.witness.co S.witness.sc ⟨byte.offset, ho⟩⟩
    · have hpeq : byte = ⟨3, byte.offset⟩ := by cases byte; simp only [PhysicalByte.mk.injEq]; exact ⟨ha, trivial⟩
      rw [hpeq]; exact ⟨_, S.writes_25 S.witness.rf S.witness.co S.witness.sc ⟨byte.offset, ho⟩⟩
  have hwrite_rank : ∀ id byte v, g.toByteGraph.writes id byte v →
      (id = 12 ∧ sourceRank byte (.event 12) 1) ∨ (id = 25 ∧ sourceRank byte (.event 25) 2) := by
    intro id byte v hw
    obtain ⟨i, rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := S.write_cases S.witness.rf S.witness.co S.witness.sc id byte v hw
    · exact Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, i.isLt, rfl, rfl⟩)⟩
    · exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, i.isLt, rfl, rfl⟩)⟩
  have hco_struct : g.toByteGraph.CoherenceStructure := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro byte s ⟨r1, r2, h1, h2, hlt⟩
      have := hrank_uniq byte s r1 r2 h1 h2; omega
    · intro byte a b c ⟨r1, r2, h1, h2, h12⟩ ⟨r2', r3, h2', h3, h23⟩
      have := hrank_uniq byte b r2 r2' h2 h2'
      exact ⟨r1, r3, h1, h3, by omega⟩
    · intro byte a b ⟨r1, r2, h1, h2, _⟩
      exact ⟨hrank_src byte a r1 h1, hrank_src byte b r2 h2⟩
    · intro byte w v hw
      rcases hwrite_rank w byte v hw with ⟨rfl, hr⟩ | ⟨rfl, hr⟩
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, hr, by omega⟩
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, hr, by omega⟩
  have hrf_fwd : ∀ byte wr rd, g.rf byte (.event wr) rd → wr < rd := by
    intro byte wr rd h
    obtain ⟨v, hr⟩ := h.2
    rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with ⟨hs, _⟩ | ⟨wr', hs, hlt, _⟩
    · have := h.1.trans hs; cases this
    · have := WriteSource.event.inj (h.1.trans hs); subst wr'; exact hlt
  have hco_fwd : ∀ byte x y, g.co byte (.event x) (.event y) → x < y := by
    intro byte x y ⟨r1, r2, h1, h2, hlt⟩
    rcases h1 with ⟨h, _⟩ | ⟨_, _, h1', rfl⟩ | ⟨_, _, h1', rfl⟩
    · cases h
    · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, h2', rfl⟩
      · cases h
      · omega
      · injection h1' with hx; injection h2' with hy; omega
    · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | omega | cases ‹WriteSource.event _ = WriteSource.initial›
  have hfr_fwd : ∀ byte rd wr, rd ≠ wr → g.toByteGraph.fr byte rd wr → rd < wr := by
    intro byte rd wr hne ⟨src, hrf, hco⟩
    obtain ⟨v, hr⟩ := hrf.2
    rcases hco with ⟨r1, r2, h1, h2, hlt⟩
    rcases h2 with ⟨h, _⟩ | ⟨ha, _, h2', rfl⟩ | ⟨ha, _, h2', rfl⟩
    · cases h
    · -- wr = 12, so r1 = 0 (src = .initial), byte.allocation = 3
      injection h2' with hwr; subst hwr
      have hsrc0 : src = .initial := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | rfl | omega
      subst hsrc0
      rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with ⟨hs, _⟩ | ⟨w', hs, _, _⟩
      · have : rd = 12 := by
          simp only [selectedSource, ha, ite_true] at hs
          split_ifs at hs with h12 h25 <;> first | exact h12 | cases hs
        exact False.elim (hne this)
      · have := hrf.1.trans hs; cases this
    · -- wr = 25, so rd reads byte with alloc 3 and source rank < 2 → rd = 12 < 25!
      injection h2' with hwr; subst hwr
      rcases h1 with ⟨rfl, rfl⟩ | ⟨_, _, h1', rfl⟩ | ⟨_, _, _, rfl⟩
      · have hs := hrf.1
        simp only [selectedSource, ha, ite_true] at hs
        split_ifs at hs with h12 <;> first | omega | cases hs
      · subst h1'
        have hs := hrf.1
        simp only [selectedSource, ha, ite_true] at hs
        split_ifs at hs with h12 h25 <;> first | cases hs | exact False.elim (hne h25)
      · omega
  have hcause_fwd : ∀ byte x y, S.witness.cause (.single S.obs) byte x y → x < y :=
    ExecutionGraph.PlainEvents.cause_forward g plain hno_rel (fun _ _ h => h) hpo_fwd hcomp_fwd
      hrf_fwd S.witness.barriers S.witness.mbarriers
  have hsel_ex : ∀ rd byte, g.toByteGraph.readsByte rd byte →
      g.toByteGraph.sourceExists byte (selectedSource byte rd) := by
    intro rd byte ⟨v, hr⟩
    rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with ⟨hs, _⟩ | ⟨w, hs, _, hw⟩
    · rw [hs]; exact ⟨S.initial byte, rfl⟩
    · rw [hs]; exact ⟨v, hw⟩
  have hstrong_atom : ∀ k1 k2 o1 a1 o2 a2 x y,
      g.event? x = some (atomicCEvent S.p k1 (by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega) o1 a1) →
      g.event? y = some (atomicCEvent S.p k2 (by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega) o2 a2) →
      g.toByteGraph.strong g.po x y := by
    intro k1 k2 o1 a1 o2 a2 x y hx hy
    have hnw : S.p.base .outC + 4 ≤ 2^64 := by have := S.pre.noWrap .outC; simp [Buffer.bytes] at *; omega
    let mx : MemoryOperation SymbolicByte := ⟨.gpuThread (thread k1), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
      some (globalU32Access S.p .outC 0 (by omega) o1), some (globalU32Access S.p .outC 0 (by omega) (o1 + a1))⟩
    let my : MemoryOperation SymbolicByte := ⟨.gpuThread (thread k2), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
      some (globalU32Access S.p .outC 0 (by omega) o2), some (globalU32Access S.p .outC 0 (by omega) (o2 + a2))⟩
    refine ⟨mx, my, ?_, ?_, ?_, rfl, ?_⟩
    · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hx, atomicCEvent, Event.memory?, mx]
    · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hy, atomicCEvent, Event.memory?, my]
    · refine Or.inr (Or.inr ⟨.gpu, .gpu, rfl, rfl, ?_, ?_⟩)
      · change (thread k1).cta.cluster.device = (thread k2).cta.cluster.device
        rw [thread_device k1, thread_device k2]
      · change (thread k2).cta.cluster.device = (thread k1).cta.cluster.device
        rw [thread_device k1, thread_device k2]
    · intro first last hf hl
      simp only [mx, my, Option.some.injEq] at hf hl
      rcases hf with rfl | rfl <;> rcases hl with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  have hsc : g.SCStructure := by
    have noSC : ∀ id, ¬ g.isSC id := by
      rintro id ⟨ev, he, _, hk⟩
      have hp := plain id ev he
      simp [PlainEvent, hk] at hp
    refine ⟨?_, fun _ _ h => False.elim h, fun x _ _ hx _ _ => False.elim (noSC x hx)⟩
    intro id hp
    have hempty : ∀ x y : Nat, ¬ Rel.TC (fun _ _ : Nat => False) x y := by
      intro x y h; induction h with | edge h => cases h | tail _ h _ => cases h
    exact hempty id id hp
  have hmem : g.toByteGraph.MemoryAxioms g.po (S.witness.cause (.single S.obs)) := by
    intro _
    refine ⟨?_, ?_, hco_struct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. sources
    · intro rd byte hrd _
      exact ⟨selectedSource byte rd, hsel_ex rd byte hrd, ⟨rfl, hrd⟩, fun _ hs' => hs'.1⟩
    -- 2. values
    · intro rd byte src v hr _ hrf
      rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with ⟨hs, hinit⟩ | ⟨w, hs, _, hw⟩
      · rw [hrf.1, hs]; exact hinit
      · rw [hrf.1, hs]; exact hw
    -- 4. coherenceComparability
    · intro byte x y vx vy hne hwx hwy _
      rcases hwrite_rank x byte vx hwx with ⟨rfl, hrx⟩ | ⟨rfl, hrx⟩ <;>
        rcases hwrite_rank y byte vy hwy with ⟨rfl, hry⟩ | ⟨rfl, hry⟩
      · exact False.elim (hne rfl)
      · exact Or.inl ⟨1, 2, hrx, hry, by omega⟩
      · exact Or.inr ⟨1, 2, hry, hrx, by omega⟩
      · exact False.elim (hne rfl)
    -- 5. coherenceRaces
    · intro byte x y hrace
      obtain ⟨_, _, _, hns⟩ := hrace
      constructor <;> intro hco
      · obtain ⟨r1, r2, h1, h2, hlt⟩ := hco
        rcases h1 with ⟨h, _⟩ | ⟨_, _, h1', rfl⟩ | ⟨_, _, h1', rfl⟩
        · cases h
        · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, h2', rfl⟩
          · cases h
          · omega
          · injection h1' with hx; injection h2' with hy; subst hx; subst hy
            exact hns (hstrong_atom 0 1 _ _ _ _ 12 25 (S.event_12 _ _ _) (S.event_25 _ _ _))
        · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | omega | cases ‹WriteSource.event _ = WriteSource.initial›
      · obtain ⟨r1, r2, h1, h2, hlt⟩ := hco
        rcases h1 with ⟨h, _⟩ | ⟨_, _, h1', rfl⟩ | ⟨_, _, h1', rfl⟩
        · cases h
        · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, h2', rfl⟩
          · cases h
          · omega
          · injection h1' with hy; injection h2' with hx; subst hx; subst hy
            exact hns (hstrong_atom 1 0 _ _ _ _ 25 12 (S.event_25 _ _ _) (S.event_12 _ _ _))
        · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | omega | cases ‹WriteSource.event _ = WriteSource.initial›
    -- 6. coherence
    · intro x y byte vx vy hwx hwy hc
      have hlt := hcause_fwd byte x y hc
      rcases hwrite_rank x byte vx hwx with ⟨rfl, hrx⟩ | ⟨rfl, hrx⟩ <;>
        rcases hwrite_rank y byte vy hwy with ⟨rfl, hry⟩ | ⟨rfl, hry⟩
      · omega
      · exact ⟨1, 2, hrx, hry, by omega⟩
      · omega
      · omega
    -- 7. singleCopy
    · intro rd wr b c src _ ⟨vb, hwb⟩ ⟨vc, hwc⟩ hrf hco hother
      obtain ⟨_, rfl, _⟩ := S.write_cases S.witness.rf S.witness.co S.witness.sc wr b vb hwb
      obtain ⟨_, rfl, _⟩ := S.write_cases S.witness.rf S.witness.co S.witness.sc wr c vc hwc
      have heq : src = .event wr := hother.1.trans hrf.1.symm
      rw [heq] at hco
      exact hco_struct.1 _ (.event wr) hco
    -- 8. rmw
    · intro atom wr b c src _ _ _ _ hco _ hbefore hrf
      have hco_ev : wr = 12 ∧ atom = 25 := by
        obtain ⟨r1, r2, h1, h2, hlt⟩ := hco
        rcases h1 with ⟨h, _⟩ | ⟨_, _, h1', rfl⟩ | ⟨_, _, h1', rfl⟩
        · cases h
        · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, h2', rfl⟩
          · cases h
          · omega
          · injection h1' with hwr; injection h2' with ha; exact ⟨hwr, ha⟩
        · rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | omega | cases ‹WriteSource.event _ = WriteSource.initial›
      rcases hco_ev with ⟨rfl, rfl⟩
      obtain ⟨r1, r2, h1, h2, hlt⟩ := hbefore
      have hc3 : c.allocation = 3 := by
        rcases h2 with ⟨h, _⟩ | ⟨ha, _, _, _⟩ | ⟨ha, _, _, _⟩ <;> first | cases h | exact ha
      have hsrc0 : src = .initial := by
        rcases h2 with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, hbad, rfl⟩
        · cases h
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | rfl | omega
        · cases hbad
      subst hsrc0
      have hs := hrf.1
      simp [selectedSource, hc3] at hs
    -- 9. scPerLocation
    · intro slice _ id hpath
      apply Nat.lt_irrefl id
      apply Rel.tc_of_transitive (r := fun x y : Nat => x < y) (fun {_ _ _} h k => Nat.lt_trans h k)
      apply Rel.tc_mono (s := fun x y : Nat => x < y) _ hpath
      rintro x y ⟨_, h, _⟩
      rcases h with hpo | ⟨_, byte, hc⟩
      · exact hpo_fwd x y hpo
      · rcases hc with hr | hco | ⟨hne, hf⟩
        · exact hrf_fwd byte x y hr
        · exact hco_fwd byte x y hco
        · exact hfr_fwd byte x y hne hf
    -- 10. readBeforeWrite
    · intro rd wr byte _ _ hc hrf
      have h1 := hcause_fwd byte rd wr hc
      have h2 := hrf_fwd byte wr rd hrf
      omega
    -- 11. writeBeforeRead
    · intro wr rd byte src v hw _ hc hco hrf
      have h1 := hcause_fwd byte wr rd hc
      obtain ⟨i, rfl, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := S.write_cases S.witness.rf S.witness.co S.witness.sc wr byte v hw
      · -- wr = 12, so 12 < rd and src <co .event 12 → src = .initial
        obtain ⟨r1, r2, h1', h2', hlt⟩ := hco
        have hsrc0 : src = .initial := by
          rcases h2' with ⟨h, _⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, h, _⟩
          · cases h
          · rcases h1' with ⟨rfl, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> first | rfl | omega
          · cases h
        subst hsrc0
        have hs := hrf.1
        unfold selectedSource at hs
        simp only [ite_true, show rd ≠ 12 by omega, ite_false] at hs
        split_ifs at hs <;> cases hs
      · -- wr = 25, so 25 < rd and src <co .event 25 → src ∈ {.initial, .event 12}
        obtain ⟨r1, r2, h1', h2', hlt⟩ := hco
        have hsrc : src = .initial ∨ src = .event 12 := by
          rcases h2' with ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, rfl⟩
          · cases h
          · cases h
          · rcases h1' with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · omega
        have hs := hrf.1
        unfold selectedSource at hs
        simp only [ite_true, show rd ≠ 12 by omega, show rd ≠ 25 by omega, ite_false] at hs
        rcases hsrc with rfl | rfl <;> cases hs
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead g plain)
      faultFree := ExecutionCandidate.complete_faultFree _ S.exec_complete
      ownership := hown
      programPoints := hpp_unique
      asyncIdentities := ExecutionGraph.PlainEvents.async_identities g plain
      asyncSlots := ExecutionGraph.PlainEvents.async_origins_unique g plain
      readsFromEndpoints := fun byte src rd h => ⟨h.2, by rw [h.1]; exact hsel_ex rd byte h.2⟩
      coherenceEndpoints := fun byte a b h => hco_struct.2.2.1 byte a b h
      scStructure := hsc
      proxyFenceForms := fun id pt f h => by
        change g.proxyFence? id = some (pt, f) at h
        rw [ExecutionGraph.PlainEvents.no_proxyFence g plain] at h; cases h
      fullBarrierArrivals := fun id pt u h => by
        change g.barrierArrival? id = some (pt, u) at h
        rw [ExecutionGraph.PlainEvents.no_barrierArrival g plain] at h; cases h
      fullBarrierReturns := fun id pt u h => by
        change g.barrierReturn? id = some (pt, u) at h
        rw [ExecutionGraph.PlainEvents.no_barrierReturn g plain] at h; cases h
      barriers := ExecutionGraph.PlainEvents.barriers g plain geometry S.witness.barriers
      mbarriers := ExecutionGraph.PlainEvents.mbarriers g plain
      mbarrierSerialization := ExecutionGraph.empty_mbarrier_serialization (S.witness.base (.single S.obs))
      bulkCompletion := ExecutionGraph.PlainEvents.bulk_completion g plain
      copyMBarrierCompletion := ExecutionGraph.PlainEvents.copy_mbarrier_completion g plain
      shuffles := ExecutionGraph.PlainEvents.shuffles g plain geometry S.witness.shuffles
      mma := ExecutionGraph.PlainEvents.mma g plain geometry S.witness.mma
      ldMatrix := ExecutionGraph.PlainEvents.ldMatrix g plain geometry S.witness.ldMatrix
      wgmma := ExecutionGraph.PlainEvents.wgmma g plain S.obs.execution S.witness.wgmma
        S.witness.wgmmaControls (S.witness.cause (.single S.obs))
      memory := hmem }

/-! ### Top-Level Non-Vacuity & Buggy Counterexample Theorems -/

/-- Joint non-vacuity for `fixedKernel` (`BUG-0050`, post-PR #3625):
for every valid layout, inputs `(A, B, E, cInit)`, and `MachineProfile`, there exists a
`Consistent`, `Complete` multi-CTA execution with inter-CTA atomic RMW accumulation. -/
theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory)
    (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
    (hpre : Pre p initial A B E cInit) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      Consistent e ∧ e.execution.Complete := by
  let S : WitnessSetup :=
    { eShift := 4#32, hShift := by decide, heIdx := eIndex_lt16_fixed
      p := p, profile := profile, initial := initial
      A := A, B := B, E := E, cInit := cInit, pre := hpre }
  exact ⟨S.obs, ⟨fixed_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩, S.exec_complete⟩

/-- Mechanized counterexample for `buggyKernel` (`BUG-0050`, pre-PR #3625):
on `A = [1, 0, 1, 0]`, `B = [0, 0, 0, 0, 1, 2, 0, 0]`, `E[0] = 0`, `E[1] = 0` (selector 0 → `B[4] = 1`),
`E[8] = 1` (selector 1 → `B[5] = 2`), `cInit = 0`, slice 1 reads `E[8]` instead of `E[1]` due to the
missing `/ kElementsPerElementE` (`shr.u32 1` vs `shr.u32 4`), producing `C[0] = 2 ≠ 1` in a
`Consistent`, `Complete` execution. -/
theorem buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory)
      (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
      (profile : MachineProfile),
      Pre p initial A B E cInit ∧
      ∃ e : ObservedExecution (buggyKernel p profile initial),
        Consistent e ∧ e.execution.Complete ∧ ¬ Post A B E cInit e.observe := by
  let A : Fin 4 → Word32 := fun i => if i.val = 0 ∨ i.val = 2 then 1#32 else 0#32
  let B : Fin 8 → Word32 := fun i => if i.val = 4 then 1#32 else if i.val = 5 then 2#32 else 0#32
  let E : Fin 16 → Word32 := fun i => if i.val = 8 then 1#32 else 0#32
  let cInit : Word32 := 0#32
  let initial := initialFor demoParams A B E cInit (fun _ => .bits 0)
  have hpre : Pre demoParams initial A B E cInit := by
    refine pre_initialFor demoParams A B E cInit (fun _ => .bits 0) rfl ?_ ?_ ?_
    · intro b; cases b <;> decide
    · intro b; cases b <;> decide
    · intro b1 b2 hne; cases b1 <;> cases b2 <;> simp at hne <;> decide
  let profile : MachineProfile := { signedDivisionRounding := .towardZero }
  let S : WitnessSetup :=
    { eShift := 1#32, hShift := by decide, heIdx := eIndex_lt16_buggy
      p := demoParams, profile := profile, initial := initial
      A := A, B := B, E := E, cInit := cInit, pre := hpre }
  refine ⟨demoParams, initial, A, B, E, cInit, profile, hpre, S.obs,
    ⟨buggy_admitted demoParams profile initial, ⟨S.witness, S.candidate_constraints⟩⟩,
    S.exec_complete, ?_⟩
  intro hpost
  have h0 := hpost ⟨0, by decide⟩
  have hlay : (memory demoParams).layout ⟨.global 0, BitVec.ofNat 64 (demoParams.base .outC + 0)⟩ = some ⟨3, 0⟩ := by
    simpa [Buffer.alloc] using memory_global_buffer demoParams hpre.noWrap hpre.disjoint .outC 0 (by decide)
  have hobs := S.obs.observe_allocated geometry.launch.device
    (BitVec.ofNat 64 (demoParams.base .outC + 0)) ⟨3, 0⟩ hlay
  change S.obs.observe ⟨3, 0⟩ = integerBytes 4 (expectedC A B E cInit) ⟨0, by decide⟩ at h0
  rw [hobs] at h0
  have hbuggy_val : S.finalC = 2#32 := by
    simp [S, WitnessSetup.finalC, WitnessSetup.part, WitnessSetup.eFin, slicePartial, eIndex, sel0, sel1, A, B, E, cInit]
  have hexp_val : expectedC A B E cInit = 1#32 := by decide
  change resultMemory initial S.finalC ⟨3, 0⟩ = integerBytes 4 (expectedC A B E cInit) ⟨0, by decide⟩ at h0
  rw [hbuggy_val, hexp_val] at h0
  have h0' : integerBytes 4 2#32 ⟨0, by decide⟩ = integerBytes 4 1#32 ⟨0, by decide⟩ := by
    simpa [resultMemory] using h0
  simp [integerBytes, bitBytes] at h0'

end Cutlass.Bug0050SparseSplitK
