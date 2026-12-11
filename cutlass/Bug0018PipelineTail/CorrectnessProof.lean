import Common.Proof.Execution.State.Observer
import cutlass.Bug0018PipelineTail.FixedConsumerTrace

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Complete Execution Extraction -/

theorem fixed_complete_events {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {A : Fin 16 → Word32} (hpre : Pre p initial A)
    (exec : ExecutionCandidate (fixedKernel p profile initial)) (hcomp : exec.Complete) :
    ∃ (vals : Nat → Word32) (s : Nat) (ready : Word32) (w : Nat → Word32),
      ready ≠ 0#32 ∧
      exec.events =
        fixedProducerEvents p hpre.aNoWrap vals hpre.kBound ++
        fixedConsumerEvents p hpre.outNoWrap hpre.kBound s ready w := by
  have hrun0 := hcomp (coord tid0)
  have hrun1 := hcomp (coord tid1)
  obtain ⟨vals, hv0⟩ := fixed_producer_backward p profile (exec.oracle (coord tid0))
    hpre.aNoWrap hpre.aAligned hpre.kPos hpre.kBound (exec.steps (coord tid0)) hrun0
  obtain ⟨s, ready, w, hready, hv1⟩ := fixed_consumer_backward p profile (exec.oracle (coord tid1))
    hpre.outNoWrap hpre.outAligned hpre.disjoint hpre.kPos hpre.kBound (exec.steps (coord tid1)) hrun1
  refine ⟨vals, s, ready, w, hready, ?_⟩
  have hthreads : geometry.threadCoords = [coord tid0, coord tid1] := by decide
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
    ExecutionCandidate.finalState, fixedKernel, hthreads, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  change (MachineState.run fixedProgram geometry (coord tid0) profile (memory p)
      (exec.oracle (coord tid0)) (exec.steps (coord tid0))).events ++
    (MachineState.run fixedProgram geometry (coord tid1) profile (memory p)
      (exec.oracle (coord tid1)) (exec.steps (coord tid1))).events = _
  rw [hv0, hv1]

/-! ### Membership Helpers for Event Lists -/

theorem mem_producerLoopEvents_iff {p : Params} {aNoWrap : p.aBase + 64 ≤ 2^64}
    {vals : Nat → Word32} {k : Nat} {hk : k ≤ 15} {ev : Event SymbolicByte} :
    ev ∈ producerLoopEvents p aNoWrap vals k hk ↔
      ∃ i : Nat, ∃ hi : i < k,
        ev = loadGlobalU32Event tid0 (p.aBase + 4 * i) (by omega) (14 + 9 * i) (vals i) ∨
        ev = storeSharedU32Event tid0 weakAttrs (4 * i) (by omega) (17 + 9 * i) (vals i) := by
  induction k with
  | zero => simp [producerLoopEvents]
  | succ k ih =>
    simp only [producerLoopEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h | h)
      · obtain ⟨i, hi, he⟩ := ih.mp h
        exact ⟨i, by omega, he⟩
      · exact ⟨k, by omega, Or.inl h⟩
      · exact ⟨k, by omega, Or.inr h⟩
    · rintro ⟨i, hi, he⟩
      by_cases hlt : i < k
      · exact Or.inl (ih.mpr ⟨i, hlt, he⟩)
      · have hik : i = k := by omega
        subst hik
        rcases he with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

theorem mem_spinZeroEvents_iff {s : Nat} {ev : Event SymbolicByte} :
    ev ∈ spinZeroEvents s ↔
      ∃ j : Nat, j < s ∧ ev = loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * j) 0#32 := by
  induction s with
  | zero => simp [spinZeroEvents]
  | succ s ih =>
    simp only [spinZeroEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj, rfl⟩ := ih.mp h; exact ⟨j, by omega, rfl⟩
      · exact ⟨s, by omega, h⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hlt : j < s
      · exact Or.inl (ih.mpr ⟨j, hlt, rfl⟩)
      · have hjEq : j = s := by omega
        subst hjEq; exact Or.inr rfl

theorem mem_consumerTileEvents_iff {s K m : Nat} {hK : K ≤ 15} {hm : m ≤ K}
    {w : Nat → Word32} {ev : Event SymbolicByte} :
    ev ∈ consumerTileEvents s K hK w m hm ↔
      ∃ j : Nat, ∃ hj : j < m,
        ev = loadSharedU32Event tid1 weakAttrs (4 * j) (by omega) (consumerTileInst s K j) (w j) := by
  induction m with
  | zero => simp [consumerTileEvents]
  | succ m ih =>
    simp only [consumerTileEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · obtain ⟨j, hj, rfl⟩ := ih.mp h; exact ⟨j, by omega, rfl⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hlt : j < m
      · exact Or.inl (ih.mpr ⟨j, hlt, rfl⟩)
      · have hjEq : j = m := by omega
        subst hjEq; exact Or.inr rfl

theorem graph_events_mem {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {aNoWrap : p.aBase + 64 ≤ 2^64} {outNoWrap : p.outBase + 4 ≤ 2^64}
    {hK : p.kTiles ≤ 15} {vals : Nat → Word32} {s : Nat} {ready : Word32} {ws : Nat → Word32}
    (hev : e.execution.events =
      fixedProducerEvents p aNoWrap vals hK ++ fixedConsumerEvents p outNoWrap hK s ready ws)
    (ev : Event SymbolicByte) :
    ev ∈ (w.graph (.single e)).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      ev ∈ fixedProducerEvents p aNoWrap vals hK ∨
      ev ∈ fixedConsumerEvents p outNoWrap hK s ready ws ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ e.domain.sites.map (fun site => observerEvent geometry.launch site (e.observed site.physical)) := by
  simp only [ConsistencyWitness.graph, ObservedExecution.toGraph,
    ObservedExecution.events, ObservedExecution.observerEvents, List.mem_append, List.mem_singleton]
  rw [hev]
  simp only [fixedKernel, List.mem_append]
  tauto

theorem observer_access_physical_unique (layout : Layout) (site : GlobalObservationSite)
    (obs : SymbolicByte) (byte : PhysicalByte) (v : SymbolicByte)
    (hres : layout site.address = some site.physical)
    (hph : (MemoryAccess.mk (singletonFootprint site.address) (fun _ => obs)).atPhysical layout byte v) :
    site.physical = byte ∧ obs = v := by
  rw [access_atPhysical_iff] at hph
  obtain ⟨i, hlay, hv⟩ := hph
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; simp [singletonFootprint] at this; omega)
  subst hi
  simp only [singletonFootprint, Footprint.byteAt, Nat.add_zero] at hlay
  have haddr : BitVec.ofNat 64 site.address.offset.toNat = site.address.offset :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt site.address.offset.isLt])
  rw [haddr] at hlay
  exact ⟨Option.some.inj (hres.symm.trans hlay), hv⟩

/-! ### Exact Write Classification -/

private theorem fixed_writes_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {aNoWrap : p.aBase + 64 ≤ 2^64} {outNoWrap : p.outBase + 4 ≤ 2^64}
    {disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase}
    {hK : p.kTiles ≤ 15} {vals : Nat → Word32} {s : Nat} {ready : Word32} {ws : Nat → Word32}
    (hev : e.execution.events =
      fixedProducerEvents p aNoWrap vals hK ++ fixedConsumerEvents p outNoWrap hK s ready ws)
    (id : Nat) (byte : PhysicalByte) (written : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes id byte written) :
    (∃ (i : Nat) (hi : i < p.kTiles) (b : Fin 4),
      byte = ⟨3, 4 * i + b.val⟩ ∧ written = integerBytes 4 (vals i) b ∧
      (w.graph (.single e)).event? id =
        some (storeSharedU32Event tid0 weakAttrs (4 * i) (by omega) (17 + 9 * i) (vals i))) ∨
    (∃ b : Fin 4,
      byte = ⟨3, 64 + b.val⟩ ∧ written = integerBytes 4 1#32 b ∧
      (w.graph (.single e)).event? id =
        some (storeSharedU32Event tid0 relAttrs 64 (by decide) (15 + 9 * p.kTiles) 1#32)) ∨
    (∃ b : Fin 4,
      byte = ⟨2, b.val⟩ ∧ written = integerBytes 4 (wordSum ws p.kTiles) b ∧
      (w.graph (.single e)).event? id =
        some (storeGlobalU32Event tid1 p.outBase outNoWrap (consumerStoreInst s p.kTiles) (wordSum ws p.kTiles))) := by
  let g := w.graph (.single e)
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases he : g.event? id with
  | none => simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    have hmem : ev ∈ g.events := List.mem_of_getElem? he
    rw [graph_events_mem hev] at hmem
    rcases hmem with rfl | hprod | hcons | rfl | hobs
    · simp [Event.memory?] at hm
    · simp only [fixedProducerEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hprod
      rcases hprod with ((rfl | rfl | rfl | rfl) | hloop) | (rfl | rfl)
      · simp [startEvent, Event.memory?] at hm
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param32Event, Event.memory?] at hm; subst hm; cases hwr
      · obtain ⟨i, hi, rfl | rfl⟩ := mem_producerLoopEvents_iff.mp hloop
        · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
        · simp [storeSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
          have hph' : (sharedU32Access (4 * i) (by omega) (vals i)).atPhysical (memory p).layout byte written := hph
          rw [shared_atPhysical_iff] at hph'
          obtain ⟨b, hb, hv⟩ := hph'
          exact Or.inl ⟨i, hi, b, hb, hv, rfl⟩
      · simp [storeSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
        have hph' : (sharedU32Access 64 (by decide) 1#32).atPhysical (memory p).layout byte written := hph
        rw [shared_atPhysical_iff] at hph'
        obtain ⟨b, hb, hv⟩ := hph'
        exact Or.inr (Or.inl ⟨b, hb, hv, rfl⟩)
      · simp [exitEvent, Event.memory?] at hm
    · simp only [fixedConsumerEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcons
      rcases hcons with (((((rfl | rfl | rfl | rfl) | hspin) | rfl) | htile) | (rfl | rfl))
      · simp [startEvent, Event.memory?] at hm
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param32Event, Event.memory?] at hm; subst hm; cases hwr
      · obtain ⟨_, _, rfl⟩ := mem_spinZeroEvents_iff.mp hspin
        simp [loadSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
      · obtain ⟨_, _, rfl⟩ := mem_consumerTileEvents_iff.mp htile
        simp [loadSharedU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [storeGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
        have hph' : (globalU32Access p.outBase outNoWrap (wordSum ws p.kTiles)).atPhysical (memory p).layout byte written := hph
        rw [globalOut_atPhysical_iff p outNoWrap disjoint] at hph'
        obtain ⟨b, hb, hv⟩ := hph'
        exact Or.inr (Or.inr ⟨b, hb, hv, rfl⟩)
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · obtain ⟨site, _, rfl⟩ := List.mem_map.mp hobs
      simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

/-! ### Causality Helpers (Observer Completion & Shared Moral Strength) -/

private theorem fixed_out_cause_to_observer {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness}
    {aNoWrap : p.aBase + 64 ≤ 2^64} {outNoWrap : p.outBase + 4 ≤ 2^64}
    {disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase}
    {hK : p.kTiles ≤ 15} {vals : Nat → Word32} {s : Nat} {ready : Word32} {ws : Nat → Word32}
    (hev : e.execution.events =
      fixedProducerEvents p aNoWrap vals hK ++ fixedConsumerEvents p outNoWrap hK s ready ws)
    (wid rid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (b : Fin 4) (hsp : site.physical = ⟨2, b.val⟩)
    (hew : (w.graph (.single e)).event? wid =
      some (storeGlobalU32Event tid1 p.outBase outNoWrap (consumerStoreInst s p.kTiles) (wordSum ws p.kTiles)))
    (her : (w.graph (.single e)).event? rid =
      some (observerEvent geometry.launch site (e.observed site.physical))) :
    w.cause (.single e) site.physical wid rid := by
  let g := w.graph (.single e)
  have hexit_mem : exitEvent tid1 (consumerExitInst s p.kTiles) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inl (by simp [fixedConsumerEvents]))))
  obtain ⟨exitId, hexit⟩ := List.mem_iff_getElem?.mp hexit_mem
  change g.event? exitId = some _ at hexit
  have hend_mem : (⟨.boundary geometry.launch, .boundary .kernelEnd⟩ : Event SymbolicByte) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨endId, hend⟩ := List.mem_iff_getElem?.mp hend_mem
  change g.event? endId = some _ at hend
  have hr : g.memory? rid = some
      ⟨.observer geometry.launch, .load, ⟨.relaxed, some .sys, .generic⟩,
       some ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩, none⟩ := by
    simp [g, ExecutionGraph.memory?, her, observerEvent, Event.memory?]
  have hraddr : g.accessesAddress rid site.address site.physical :=
    ⟨e.domain.resolved site hs, _, ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩,
      hr, Or.inl rfl, by simp [singletonFootprint, Footprint.contains]⟩
  have hdone : g.completionSW exitId endId :=
    Or.inl ⟨_, _, ⟨thread tid1, consumerExitInst s p.kTiles, 0, 0⟩, geometry.launch, hexit, hend,
      rfl, rfl, rfl, rfl, thread_launch tid1⟩
  have hobs : g.completionSW endId rid :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, hend, her, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  let wrAcc := globalU32Access p.outBase outNoWrap (wordSum ws p.kTiles)
  have hm : g.memory? wid = some ⟨.gpuThread (thread tid1), .store, weakAttrs, none, some wrAcc⟩ := by
    simp [g, ExecutionGraph.memory?, hew, storeGlobalU32Event, Event.memory?, wrAcc]
  let waddr := wrAcc.footprint.byteAt b
  have hlay : (memory p).layout waddr = some site.physical := by
    rw [hsp]; exact globalOut_byte_resolves p outNoWrap disjoint _ b
  have hcont : wrAcc.footprint.contains waddr := by
    have hb := b.isLt
    have hm1 : p.outBase % 2^64 = p.outBase := Nat.mod_eq_of_lt (by omega)
    have hm2 : (p.outBase + b.val) % 2^64 = p.outBase + b.val := Nat.mod_eq_of_lt (by omega)
    simp only [waddr, wrAcc, globalU32Access, Footprint.byteAt, Footprint.contains,
      BitVec.toNat_ofNat, hm1, hm2]
    exact ⟨trivial, by omega, by omega⟩
  have hwaddr : g.accessesAddress wid waddr site.physical :=
    ⟨hlay, _, wrAcc, hm, Or.inr rfl, hcont⟩
  have hpo : g.po wid exitId := by
    refine ⟨⟨thread tid1, consumerStoreInst s p.kTiles, 0, 0⟩,
      ⟨thread tid1, consumerExitInst s p.kTiles, 0, 0⟩,
      by simp [g, ExecutionGraph.programPoint, hew, storeGlobalU32Event, Event.programPoint, EventOrigin.programPoint],
      by simp [ExecutionGraph.programPoint, hexit, exitEvent, Event.programPoint, EventOrigin.programPoint],
      rfl, Or.inl (by dsimp only; unfold consumerStoreInst consumerExitInst; omega)⟩
  have hord := g.completion_cause_from_exit w.barriers site.physical wid exitId endId rid
    waddr site.address .generic .generic hwaddr hraddr ⟨_, hm, rfl⟩ ⟨_, hr, rfl⟩
    (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical hord)

private theorem flag_rel_acq_strong (g : ExecutionGraph SymbolicByte) (wId rId : Nat)
    (iw ir : Nat) (vw vr : Word32)
    (hw : g.event? wId = some (storeSharedU32Event tid0 relAttrs 64 (by decide) iw vw))
    (hr : g.event? rId = some (loadSharedU32Event tid1 acqAttrs 64 (by decide) ir vr)) :
    g.toByteGraph.strong g.po wId rId := by
  let mw : MemoryOperation SymbolicByte :=
    ⟨.gpuThread (thread tid0), .store, relAttrs, none, some (sharedU32Access 64 (by decide) vw)⟩
  let mr : MemoryOperation SymbolicByte :=
    ⟨.gpuThread (thread tid1), .load, acqAttrs, some (sharedU32Access 64 (by decide) vr), none⟩
  refine ⟨mw, mr, ?_, ?_, ?_, rfl, ?_⟩
  · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw, storeSharedU32Event, Event.memory?, mw]
  · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hr, loadSharedU32Event, Event.memory?, mr]
  · refine Or.inr (Or.inr ⟨.cta, .cta, rfl, rfl, ?_, ?_⟩)
    · change (thread tid0).cta = (thread tid1).cta; rw [thread_cta tid0, thread_cta tid1]
    · change (thread tid1).cta = (thread tid0).cta; rw [thread_cta tid0, thread_cta tid1]
  · intro first last hf hl
    rcases hf with hf | hf <;> rcases hl with hl | hl
    · cases hf
    · cases hf
    · have ha := Option.some.inj hf; have hb := Option.some.inj hl
      subst first; subst last; exact ⟨rfl, rfl, rfl⟩
    · cases hl

/-! ### No Mixed-Size Races (Unconditional, Before `acquireReleaseSW`) -/

private theorem shared_event_shape {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {aNoWrap : p.aBase + 64 ≤ 2^64} {outNoWrap : p.outBase + 4 ≤ 2^64}
    {disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase}
    {hK : p.kTiles ≤ 15} {vals : Nat → Word32} {s : Nat} {ready : Word32} {ws : Nat → Word32}
    (hev : e.execution.events =
      fixedProducerEvents p aNoWrap vals hK ++ fixedConsumerEvents p outNoWrap hK s ready ws)
    (id : Nat) (byte : PhysicalByte) (h3 : byte.allocation = 3)
    (hacc : (∃ v, (w.graph (.single e)).toByteGraph.reads id byte v) ∨
            (∃ v, (w.graph (.single e)).toByteGraph.writes id byte v)) :
    ∃ m, (w.graph (.single e)).toByteGraph.operation id = some m ∧
      m.wellFormed ∧
      ∀ acc, (m.read = some acc ∨ m.write = some acc) →
        acc.footprint.size = 4 ∧ acc.footprint.base.toNat % 4 = 0 := by
  let g := w.graph (.single e)
  have hmem_op : ∃ op acc, g.toByteGraph.operation id = some op ∧
      (op.read = some acc ∨ op.write = some acc) ∧
      ∃ v, acc.atPhysical (memory p).layout byte v := by
    rcases hacc with ⟨v, op, hop, acc, hrd, hph⟩ | ⟨v, op, hop, acc, hwr, hph⟩
    · exact ⟨op, acc, hop, Or.inl hrd, v, hph⟩
    · exact ⟨op, acc, hop, Or.inr hwr, v, hph⟩
  obtain ⟨op, acc0, hop, hacc0, v0, hph0⟩ := hmem_op
  cases he : g.event? id with
  | none => simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    have hmem : ev ∈ g.events := List.mem_of_getElem? he
    rw [graph_events_mem hev] at hmem
    rcases hmem with rfl | hprod | hcons | rfl | hobs
    · simp [Event.memory?] at hm
    · simp only [fixedProducerEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hprod
      rcases hprod with ((rfl | rfl | rfl | rfl) | hloop) | (rfl | rfl)
      · simp [startEvent, Event.memory?] at hm
      · simp [param64Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h <;> try cases h
        have hph' : (param64Access p 0).atPhysical (memory p).layout byte v0 := hph0
        rw [param64_atPhysical_iff] at hph'; obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · simp [param64Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h <;> try cases h
        have hph' : (param64Access p 1).atPhysical (memory p).layout byte v0 := hph0
        rw [param64_atPhysical_iff] at hph'; obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · simp [param32Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h <;> try cases h
        have hph' : (param32Access p).atPhysical (memory p).layout byte v0 := hph0
        rw [param32_atPhysical_iff] at hph'; obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · obtain ⟨i, hi, rfl | rfl⟩ := mem_producerLoopEvents_iff.mp hloop
        · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm
          rcases hacc0 with h | h <;> try cases h
          have hph' : (globalU32Access (p.aBase + 4 * i) (by omega) (vals i)).atPhysical (memory p).layout byte v0 := hph0
          rw [globalA_atPhysical_iff p aNoWrap i (by omega)] at hph'
          obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
        · simp [storeSharedU32Event, Event.memory?] at hm; subst hm
          refine ⟨_, hop, by simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed, weakAttrs], ?_⟩
          rintro a (h | h); · cases h
          cases h; refine ⟨rfl, ?_⟩
          simp only [sharedU32Access, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * i < 2^64)]; omega
      · simp [storeSharedU32Event, Event.memory?] at hm; subst hm
        refine ⟨_, hop, by simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed, relAttrs], ?_⟩
        rintro a (h | h); · cases h
        cases h; exact ⟨rfl, by simp [sharedU32Access]⟩
      · simp [exitEvent, Event.memory?] at hm
    · simp only [fixedConsumerEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcons
      rcases hcons with (((((rfl | rfl | rfl | rfl) | hspin) | rfl) | htile) | (rfl | rfl))
      · simp [startEvent, Event.memory?] at hm
      · simp [param64Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h <;> try cases h
        have hph' : (param64Access p 0).atPhysical (memory p).layout byte v0 := hph0
        rw [param64_atPhysical_iff] at hph'; obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · simp [param64Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h <;> try cases h
        have hph' : (param64Access p 1).atPhysical (memory p).layout byte v0 := hph0
        rw [param64_atPhysical_iff] at hph'; obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · simp [param32Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h <;> try cases h
        have hph' : (param32Access p).atPhysical (memory p).layout byte v0 := hph0
        rw [param32_atPhysical_iff] at hph'; obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · obtain ⟨_, _, rfl⟩ := mem_spinZeroEvents_iff.mp hspin
        simp [loadSharedU32Event, Event.memory?] at hm; subst hm
        refine ⟨_, hop, by simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed, acqAttrs], ?_⟩
        rintro a (h | h); swap; · cases h
        cases h; exact ⟨rfl, by simp [sharedU32Access]⟩
      · simp [loadSharedU32Event, Event.memory?] at hm; subst hm
        refine ⟨_, hop, by simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed, acqAttrs], ?_⟩
        rintro a (h | h); swap; · cases h
        cases h; exact ⟨rfl, by simp [sharedU32Access]⟩
      · obtain ⟨j, hj, rfl⟩ := mem_consumerTileEvents_iff.mp htile
        simp [loadSharedU32Event, Event.memory?] at hm; subst hm
        refine ⟨_, hop, by simp [MemoryOperation.wellFormed, MemoryAttributes.wellFormed, weakAttrs], ?_⟩
        rintro a (h | h); swap; · cases h
        cases h; refine ⟨rfl, ?_⟩
        simp only [sharedU32Access, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * j < 2^64)]; omega
      · simp [storeGlobalU32Event, Event.memory?] at hm; subst hm
        rcases hacc0 with h | h; · cases h
        cases h
        have hph' : (globalU32Access p.outBase outNoWrap (wordSum ws p.kTiles)).atPhysical (memory p).layout byte v0 := hph0
        rw [globalOut_atPhysical_iff p outNoWrap disjoint] at hph'
        obtain ⟨_, hb, _⟩ := hph'; rw [hb] at h3; cases h3
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · obtain ⟨site, hs, rfl⟩ := List.mem_map.mp hobs
      simp [observerEvent, Event.memory?] at hm; subst hm
      rcases hacc0 with h | h; swap; · cases h
      cases h
      obtain ⟨hsp, _⟩ := observer_access_physical_unique (memory p).layout site _ byte v0
        (e.domain.resolved site hs) hph0
      obtain ⟨d, hd⟩ := e.domain.global site hs
      have hlay := e.domain.resolved site hs
      rw [hsp] at hlay
      rcases site with ⟨⟨sp, off⟩, phys⟩
      dsimp only at hd hlay
      subst hd
      cases d with
      | zero =>
        simp only [fixedKernel, memory] at hlay
        split_ifs at hlay <;> (injection hlay with hb; rw [← hb] at h3; cases h3)
      | succ _ => simp [fixedKernel, memory] at hlay

private theorem fixed_noMixedSizeRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {aNoWrap : p.aBase + 64 ≤ 2^64} {outNoWrap : p.outBase + 4 ≤ 2^64}
    {disjoint : p.aBase + 64 ≤ p.outBase ∨ p.outBase + 4 ≤ p.aBase}
    {hK : p.kTiles ≤ 15} {vals : Nat → Word32} {s : Nat} {ready : Word32} {ws : Nat → Word32}
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events =
      fixedProducerEvents p aNoWrap vals hK ++ fixedConsumerEvents p outNoWrap hK s ready ws) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace (w.graph (.single e)).po (w.cause (.single e)) := by
  let g := w.graph (.single e)
  intro x y hrace
  obtain ⟨byte, ⟨hne, hov, hconf⟩, hnc1, hnc2, _⟩ := hrace
  have hbyte : byte.allocation = 3 ∨ byte.allocation = 2 := by
    rcases hconf with ⟨⟨vx, hwx⟩, _⟩ | ⟨_, ⟨vy, hwy⟩⟩
    · rcases fixed_writes_cases (disjoint := disjoint) hev x byte vx hwx with
        ⟨_, _, _, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases fixed_writes_cases (disjoint := disjoint) hev y byte vy hwy with
        ⟨_, _, _, rfl, _, _⟩ | ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  rcases hbyte with h3 | h2
  · have hax : (∃ v, g.toByteGraph.reads x byte v) ∨ (∃ v, g.toByteGraph.writes x byte v) := by
      rcases hconf with ⟨hw, _⟩ | ⟨hr, _⟩
      · exact Or.inr hw
      · exact Or.inl hr
    have hay : (∃ v, g.toByteGraph.reads y byte v) ∨ (∃ v, g.toByteGraph.writes y byte v) := by
      rcases hconf with ⟨_, h⟩ | ⟨_, hw⟩
      · exact h
      · exact Or.inr hw
    obtain ⟨mx, hmx, hwfx, hsx⟩ := shared_event_shape (disjoint := disjoint) hev x byte h3 hax
    obtain ⟨my, hmy, hwfy, hsy⟩ := shared_event_shape (disjoint := disjoint) hev y byte h3 hay
    exact ByteGraph.uniformSize_of_aligned_overlap g.toByteGraph x y mx my 4 hmx hmy hwfx hwfy hsx hsy hov
  · -- Allocation 2: only write is Consumer store, only read is Observer -> causally ordered!
    exfalso
    have hout_no_race : ∀ a b va, g.toByteGraph.writes a byte va →
        ((∃ vb, g.toByteGraph.reads b byte vb) ∨ (∃ vb, g.toByteGraph.writes b byte vb)) →
        a ≠ b → w.cause (.single e) byte a b := by
      intro a b va hwa hacc hab
      rcases fixed_writes_cases (disjoint := disjoint) hev a byte va hwa with
        ⟨_, _, _, hb, _, _⟩ | ⟨_, hb, _, _⟩ | ⟨bi, hb, _, hea⟩
      · rw [hb] at h2; cases h2
      · rw [hb] at h2; cases h2
      · rcases hacc with ⟨vb, op, hop, acc, hrd, hph⟩ | ⟨vb, hwb⟩
        · cases heb : g.event? b with
          | none => simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, heb] at hop
          | some evb =>
            have hmb : evb.memory? = some op := by simpa [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, heb] using hop
            have hmem : evb ∈ g.events := List.mem_of_getElem? heb
            rw [graph_events_mem hev] at hmem
            rcases hmem with rfl | hprod | hcons | rfl | hobs
            · simp [Event.memory?] at hmb
            · simp only [fixedProducerEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hprod
              rcases hprod with ((rfl | rfl | rfl | rfl) | hloop) | (rfl | rfl)
              · simp [startEvent, Event.memory?] at hmb
              · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (param64Access p 0).atPhysical (memory p).layout byte vb := hph
                rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (param64Access p 1).atPhysical (memory p).layout byte vb := hph
                rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · simp [param32Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (param32Access p).atPhysical (memory p).layout byte vb := hph
                rw [param32_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · obtain ⟨i, hi, rfl | rfl⟩ := mem_producerLoopEvents_iff.mp hloop
                · simp [loadGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
                  have hph' : (globalU32Access (p.aBase + 4 * i) (by omega) (vals i)).atPhysical (memory p).layout byte vb := hph
                  rw [globalA_atPhysical_iff p aNoWrap i (by omega)] at hph'
                  obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
                · simp [storeSharedU32Event, Event.memory?] at hmb; subst hmb; cases hrd
              · simp [storeSharedU32Event, Event.memory?] at hmb; subst hmb; cases hrd
              · simp [exitEvent, Event.memory?] at hmb
            · simp only [fixedConsumerEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcons
              rcases hcons with (((((rfl | rfl | rfl | rfl) | hspin) | rfl) | htile) | (rfl | rfl))
              · simp [startEvent, Event.memory?] at hmb
              · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (param64Access p 0).atPhysical (memory p).layout byte vb := hph
                rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (param64Access p 1).atPhysical (memory p).layout byte vb := hph
                rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · simp [param32Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (param32Access p).atPhysical (memory p).layout byte vb := hph
                rw [param32_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · obtain ⟨_, _, rfl⟩ := mem_spinZeroEvents_iff.mp hspin
                simp [loadSharedU32Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (sharedU32Access 64 (by decide) 0#32).atPhysical (memory p).layout byte vb := hph
                rw [shared_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · simp [loadSharedU32Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (sharedU32Access 64 (by decide) ready).atPhysical (memory p).layout byte vb := hph
                rw [shared_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · obtain ⟨j, hj, rfl⟩ := mem_consumerTileEvents_iff.mp htile
                simp [loadSharedU32Event, Event.memory?] at hmb; subst hmb; cases hrd
                have hph' : (sharedU32Access (4 * j) (by omega) (ws j)).atPhysical (memory p).layout byte vb := hph
                rw [shared_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; rw [h] at h2; cases h2
              · simp [storeGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
              · simp [exitEvent, Event.memory?] at hmb
            · simp [Event.memory?] at hmb
            · obtain ⟨site, hs, rfl⟩ := List.mem_map.mp hobs
              simp [observerEvent, Event.memory?] at hmb; subst hmb; cases hrd
              obtain ⟨hsp, _⟩ := observer_access_physical_unique (memory p).layout site _ byte vb
                (e.domain.resolved site hs) hph
              rw [← hsp]
              exact fixed_out_cause_to_observer (disjoint := disjoint) hev a b site hs bi (hsp.trans hb) hea heb
        · rcases fixed_writes_cases (disjoint := disjoint) hev b byte vb hwb with
            ⟨_, _, _, hb', _, _⟩ | ⟨_, hb', _, _⟩ | ⟨_, _, _, heb⟩
          · rw [hb'] at h2; cases h2
          · rw [hb'] at h2; cases h2
          · exact False.elim (hab (hc.programPoints a b ⟨thread tid1, consumerStoreInst s p.kTiles, 0, 0⟩
              (by simp [g, ExecutionGraph.programPoint, hea, storeGlobalU32Event, Event.programPoint, EventOrigin.programPoint])
              (by simp [g, ExecutionGraph.programPoint, heb, storeGlobalU32Event, Event.programPoint, EventOrigin.programPoint])))
    rcases hconf with ⟨⟨vx, hwx⟩, hacc⟩ | ⟨⟨vx, hrx⟩, ⟨vy, hwy⟩⟩
    · exact hnc1 (hout_no_race x y vx hwx hacc hne)
    · exact hnc2 (hout_no_race y x vy hwy (Or.inl ⟨vx, hrx⟩) hne.symm)

/-! ### Universal Functional Correctness (`fixed_universal_correctness`) -/

/-- Universal functional correctness of `fixedKernel` (`BUG-0018`, CUTLASS PR #2275):
for every `1 ≤ kTiles ≤ 15`, arbitrary 4-byte aligned disjoint buffers `(A, out)`,
arbitrary inputs `A : Fin 16 → Word32`, arbitrary `MachineProfile`, and arbitrary spin-wait
iterations `s ≥ 0`, every `Consistent`, `Complete` execution observes the exact prefix sum
`expectedSum A p.kTiles` in `out[0]` — with zero out-of-bounds `smem[K]` reads. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory) (A : Fin 16 → Word32)
    (hpre : Pre p initial A) (profile : MachineProfile)
    (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post p A e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  obtain ⟨vals, s, ready, ws, hready, hev⟩ := fixed_complete_events hpre e.execution hcomp
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace (disjoint := hpre.disjoint) hc hev)
  -- Step 1: Producer loads A[i] observe initial A[i] (alloc 1 is read-only)
  have hvals_eq : ∀ i (hi : i < p.kTiles), vals i = A ⟨i, by have := hpre.kBound; omega⟩ := by
    intro i hi
    have hmem : loadGlobalU32Event tid0 (p.aBase + 4 * i) (by have := hpre.aNoWrap; have := hpre.kBound; omega)
        (14 + 9 * i) (vals i) ∈ g.events := by
      rw [graph_events_mem hev]
      refine Or.inr (Or.inl ?_)
      simp only [fixedProducerEvents, List.mem_append]
      exact Or.inl (Or.inr (mem_producerLoopEvents_iff.mpr ⟨i, hi, Or.inl rfl⟩))
    obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem
    change g.event? rid = some _ at her
    apply integerBytes_injective 4
    intro b
    let byte : PhysicalByte := ⟨1, 4 * i + b.val⟩
    have hread : g.toByteGraph.reads rid byte (integerBytes 4 (vals i) b) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her,
          loadGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
      change (globalU32Access (p.aBase + 4 * i) _ (vals i)).atPhysical (memory p).layout byte _
      rw [globalA_atPhysical_iff p hpre.aNoWrap i (by have := hpre.kBound; omega)]
      exact ⟨b, rfl, rfl⟩
    have hunwritten : ∀ wid vw, ¬ g.toByteGraph.writes wid byte vw := by
      intro wid vw hw
      rcases fixed_writes_cases (disjoint := hpre.disjoint) hev wid byte vw hw with
        ⟨_, _, _, hb, _, _⟩ | ⟨_, hb, _, _⟩ | ⟨_, hb, _, _⟩ <;>
        (have ha := congrArg PhysicalByte.allocation hb; simp [byte] at ha)
    have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
      rintro (⟨w', vw', hw', _, _⟩ | ⟨w', _, vw', _, hw', _, _, _⟩)
      · exact hunwritten w' vw' hw'
      · exact hunwritten w' vw' hw'
    exact (ByteGraph.observer_value_of_no_write g.toByteGraph g.po (w.cause (.single e))
      laws.sources laws.values rid byte (integerBytes 4 (vals i) b) hread huntainted hunwritten).trans
      (hpre.inputA ⟨i, by have := hpre.kBound; omega⟩ b)
  -- Step 2: Locate Producer's release store `wRel` and Consumer's exiting acquire load `rAcq`
  have hwRel_mem : storeSharedU32Event tid0 relAttrs 64 (by decide) (15 + 9 * p.kTiles) 1#32 ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl (by simp [fixedProducerEvents])))
  obtain ⟨wRel, hwRel⟩ := List.mem_iff_getElem?.mp hwRel_mem
  change g.event? wRel = some _ at hwRel
  have hrAcq_mem : loadSharedU32Event tid1 acqAttrs 64 (by decide) (12 + 3 * s) ready ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inl (by simp [fixedConsumerEvents]))))
  obtain ⟨rAcq, hrAcq⟩ := List.mem_iff_getElem?.mp hrAcq_mem
  change g.event? rAcq = some _ at hrAcq
  -- Step 3: Prove `g.acquireReleaseSW wRel rAcq` from `ready ≠ 0#32` and `flagInit = 0#32`
  have hstrong_flag : g.toByteGraph.strong g.po wRel rAcq :=
    flag_rel_acq_strong g wRel rAcq (15 + 9 * p.kTiles) (12 + 3 * s) 1#32 ready hwRel hrAcq
  have hstrong_ev : g.strong wRel rAcq := by
    refine ⟨_, _, hwRel, hrAcq, Or.inr (Or.inr ⟨.cta, .cta, rfl, rfl, ?_, ?_⟩), rfl, ?_⟩
    · change (thread tid0).cta = (thread tid1).cta; rw [thread_cta tid0, thread_cta tid1]
    · change (thread tid1).cta = (thread tid0).cta; rw [thread_cta tid0, thread_cta tid1]
    · rintro first last (hf | hf) (hl | hl)
      · cases hf
      · cases hf
      · cases hf; cases hl; exact ⟨rfl, rfl, rfl⟩
      · cases hl
  have hstrong_symm : ∀ a b, g.toByteGraph.strong g.po a b → g.toByteGraph.strong g.po b a := by
    intro a b ⟨ma, mb, hma, hmb, hms, hpx, hcov⟩
    refine ⟨mb, ma, hmb, hma, ?_, hpx.symm, fun f l hf hl =>
      have hc := hcov l f hl hf
      ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩⟩
    rcases hms with h | h | ⟨s1, s2, hs1, hs2, h12, h21⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨s2, s1, hs2, hs1, h21, h12⟩)
  have hdiff_byte : ∃ b0 : Fin 4, integerBytes 4 ready b0 ≠ integerBytes 4 0#32 b0 := by
    by_contra hall
    exact hready (integerBytes_injective 4 ready 0#32 (fun b => by by_contra hne; exact hall ⟨b, hne⟩))
  obtain ⟨b0, hb0⟩ := hdiff_byte
  let flagByte : PhysicalByte := ⟨3, 64 + b0.val⟩
  have hrAcq_read : g.toByteGraph.reads rAcq flagByte (integerBytes 4 ready b0) := by
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hrAcq,
        loadSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (sharedU32Access 64 (by decide) ready).atPhysical (memory p).layout flagByte _
    rw [shared_atPhysical_iff]; exact ⟨b0, rfl, rfl⟩
  have hrAcq_untainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rAcq flagByte := by
    have huniq_w : ∀ wid vw, g.toByteGraph.writes wid flagByte vw → wid = wRel := by
      intro wid vw hw
      rcases fixed_writes_cases (disjoint := hpre.disjoint) hev wid flagByte vw hw with
        ⟨i, hi, bi, hb, _, _⟩ | ⟨_, _, _, hew⟩ | ⟨_, hb, _, _⟩
      · injection hb with _ hoff; have := hpre.kBound; have := bi.isLt; omega
      · exact hc.programPoints wid wRel ⟨thread tid0, 15 + 9 * p.kTiles, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hwRel, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint])
      · have ha := congrArg PhysicalByte.allocation hb; simp [flagByte] at ha
    rintro (⟨w', vw', hw', ⟨_, _, _, _, hns⟩, _⟩ | ⟨w1, w2, v1, v2, hw1, hw2, ⟨_, ⟨hne, _, _⟩, _, _, _⟩, _⟩)
    · have := huniq_w w' vw' hw'; subst w'
      exact hns (hstrong_symm wRel rAcq hstrong_flag)
    · exact hne ((huniq_w w1 v1 hw1).trans (huniq_w w2 v2 hw2).symm)
  obtain ⟨src0, hsrc0, hrf0, _⟩ := laws.sources rAcq flagByte ⟨_, hrAcq_read⟩ hrAcq_untainted
  have hrf_wRel : g.toByteGraph.rf flagByte (.event wRel) rAcq := by
    cases src0 with
    | initial =>
      have hval := laws.values rAcq flagByte .initial (integerBytes 4 ready b0) hrAcq_read hrAcq_untainted hrf0
      change initial flagByte = integerBytes 4 ready b0 at hval
      rw [hpre.flagInit b0] at hval
      exact False.elim (hb0 hval.symm)
    | event wid =>
      obtain ⟨vw, hww⟩ := hsrc0
      rcases fixed_writes_cases (disjoint := hpre.disjoint) hev wid flagByte vw hww with
        ⟨i, hi, bi, hb, _, _⟩ | ⟨_, _, _, hew⟩ | ⟨_, hb, _, _⟩
      · injection hb with _ hoff; have := hpre.kBound; have := bi.isLt; omega
      · have heq := hc.programPoints wid wRel ⟨thread tid0, 15 + 9 * p.kTiles, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hwRel, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint])
        subst heq; exact hrf0
      · have ha := congrArg PhysicalByte.allocation hb; simp [flagByte] at ha
  have hsw : g.acquireReleaseSW wRel rAcq := by
    refine ⟨wRel, rAcq, ?_, ?_, ByteGraph.Observation.direct hstrong_flag ⟨flagByte, hrf_wRel⟩, hstrong_ev⟩
    · refine Or.inl ⟨rfl, ⟨_, hwRel, ?_⟩, _, hwRel, ?_⟩
      · simp [Event.strongWrite, storeSharedU32Event, Event.memory?, relAttrs]; exact ⟨.cta, rfl⟩
      · simp [Event.hasRelease, storeSharedU32Event, relAttrs]
    · refine Or.inl ⟨rfl, ⟨_, hrAcq, ?_⟩, _, hrAcq, ?_⟩
      · simp [Event.strongRead, loadSharedU32Event, Event.memory?, acqAttrs]; exact ⟨.cta, rfl⟩
      · simp [Event.hasAcquire, loadSharedU32Event, acqAttrs]
  -- Step 4: Every Consumer tile load `j < p.kTiles` causally follows Producer's store `smem[j]`, hence `ws j = A j`
  have hws_eq : ∀ j (hj : j < p.kTiles), ws j = A ⟨j, by have := hpre.kBound; omega⟩ := by
    intro j hj
    have hK := hpre.kBound
    have hwS_mem : storeSharedU32Event tid0 weakAttrs (4 * j) (by omega) (17 + 9 * j) (vals j) ∈ g.events := by
      rw [graph_events_mem hev]; refine Or.inr (Or.inl ?_)
      simp only [fixedProducerEvents, List.mem_append]
      exact Or.inl (Or.inr (mem_producerLoopEvents_iff.mpr ⟨j, hj, Or.inr rfl⟩))
    obtain ⟨wS, hwS⟩ := List.mem_iff_getElem?.mp hwS_mem
    change g.event? wS = some _ at hwS
    have hrS_mem : loadSharedU32Event tid1 weakAttrs (4 * j) (by omega) (consumerTileInst s p.kTiles j) (ws j) ∈ g.events := by
      rw [graph_events_mem hev]; refine Or.inr (Or.inr (Or.inl ?_))
      simp only [fixedConsumerEvents, List.mem_append]
      exact Or.inl (Or.inr (mem_consumerTileEvents_iff.mpr ⟨j, hj, rfl⟩))
    obtain ⟨rS, hrS⟩ := List.mem_iff_getElem?.mp hrS_mem
    change g.event? rS = some _ at hrS
    have hpo_prod : g.po wS wRel :=
      ⟨⟨thread tid0, 17 + 9 * j, 0, 0⟩, ⟨thread tid0, 15 + 9 * p.kTiles, 0, 0⟩,
        by simp [g, ExecutionGraph.programPoint, hwS, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint],
        by simp [g, ExecutionGraph.programPoint, hwRel, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint],
        rfl, Or.inl (by dsimp only; omega)⟩
    have hpo_cons : g.po rAcq rS :=
      ⟨⟨thread tid1, 12 + 3 * s, 0, 0⟩, ⟨thread tid1, consumerTileInst s p.kTiles j, 0, 0⟩,
        by simp [g, ExecutionGraph.programPoint, hrAcq, loadSharedU32Event, Event.programPoint, EventOrigin.programPoint],
        by simp [g, ExecutionGraph.programPoint, hrS, loadSharedU32Event, Event.programPoint, EventOrigin.programPoint],
        rfl, Or.inl (consumerTileInst_gt_acq s p.kTiles j)⟩
    have hbase : g.ordinaryBaseCausality w.barriers wS rS :=
      Rel.tc_trans (g.po_into_ordinary_base w.barriers hpo_prod)
        (Rel.tc_trans (g.sw_into_ordinary_base w.barriers (Or.inr (Or.inr (Or.inl hsw))))
          (g.po_into_ordinary_base w.barriers hpo_cons))
    let accW := sharedU32Access (4 * j) (by omega) (vals j)
    let accR := sharedU32Access (4 * j) (by omega) (ws j)
    have hmw : g.memory? wS = some ⟨.gpuThread (thread tid0), .store, weakAttrs, none, some accW⟩ := by
      simp [g, ExecutionGraph.memory?, hwS, storeSharedU32Event, Event.memory?, accW]
    have hmr : g.memory? rS = some ⟨.gpuThread (thread tid1), .load, weakAttrs, some accR, none⟩ := by
      simp [g, ExecutionGraph.memory?, hrS, loadSharedU32Event, Event.memory?, accR]
    have hcause_all : ∀ b' : Fin 4, w.cause (.single e) ⟨3, 4 * j + b'.val⟩ wS rS := by
      intro b'
      let addr : ByteAddress := accW.footprint.byteAt b'
      have hlay : (memory p).layout addr = some ⟨3, 4 * j + b'.val⟩ :=
        shared_byte_resolves p (4 * j) (by omega) (vals j) b'
      have hcont : ∀ v : Word32, (sharedU32Access (4 * j) (by omega) v).footprint.contains addr := by
        intro v
        have hb' := b'.isLt
        have hm1 : (4 * j) % 2^64 = 4 * j := Nat.mod_eq_of_lt (by omega)
        have hm2 : (4 * j + b'.val) % 2^64 = 4 * j + b'.val := Nat.mod_eq_of_lt (by omega)
        simp only [addr, accW, sharedU32Access, Footprint.byteAt, Footprint.contains, BitVec.toNat_ofNat, hm1, hm2]
        exact ⟨trivial, by omega, by omega⟩
      have hcause_ord : g.ordinaryCause w.barriers ⟨3, 4 * j + b'.val⟩ wS rS :=
        g.generic_cause_from_base w.barriers ⟨3, 4 * j + b'.val⟩ wS rS addr
          ⟨hlay, _, accW, hmw, Or.inr rfl, hcont (vals j)⟩
          ⟨hlay, _, accR, hmr, Or.inl rfl, hcont (ws j)⟩
          ⟨_, hmw, rfl⟩ ⟨_, hmr, rfl⟩ hbase
      exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers ⟨3, 4 * j + b'.val⟩
        (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers ⟨3, 4 * j + b'.val⟩ hcause_ord)
    rw [← hvals_eq j hj]
    apply integerBytes_injective 4
    intro b
    let byte : PhysicalByte := ⟨3, 4 * j + b.val⟩
    have hread : g.toByteGraph.reads rS byte (integerBytes 4 (ws j) b) := by
      refine ⟨_, hmr, accR, rfl, ?_⟩
      change accR.atPhysical (memory p).layout byte _
      rw [shared_atPhysical_iff]; exact ⟨b, rfl, rfl⟩
    have hwrite : g.toByteGraph.writes wS byte (integerBytes 4 (vals j) b) := by
      refine ⟨_, hmw, accW, rfl, ?_⟩
      change accW.atPhysical (memory p).layout byte _
      rw [shared_atPhysical_iff]; exact ⟨b, rfl, rfl⟩
    have huniq_wS : ∀ wid vw, g.toByteGraph.writes wid byte vw → wid = wS ∧ vw = integerBytes 4 (vals j) b := by
      intro wid vw hw
      rcases fixed_writes_cases (disjoint := hpre.disjoint) hev wid byte vw hw with
        ⟨i, hi, bi, hb, hv, hew⟩ | ⟨bi, hb, _, _⟩ | ⟨_, hb, _, _⟩
      · injection hb with _ hoff
        have hbi := bi.isLt; have hbb := b.isLt
        have hij : i = j := by omega
        subst hij
        have hbeq : bi = b := Fin.ext (by omega)
        subst hbeq
        have hid := hc.programPoints wid wS ⟨thread tid0, 17 + 9 * i, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hwS, storeSharedU32Event, Event.programPoint, EventOrigin.programPoint])
        exact ⟨hid, hv⟩
      · injection hb with _ hoff; have := b.isLt; omega
      · have ha := congrArg PhysicalByte.allocation hb; simp [byte] at ha
    have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rS byte := by
      rintro (⟨w', vw', hw', ⟨byte', ⟨_, _, hconf'⟩, _, hnc2, _⟩, _⟩ | ⟨w1, w2, v1, v2, hw1, hw2, ⟨_, ⟨hne, _, _⟩, _, _, _⟩, _⟩)
      · have h1 := (huniq_wS w' vw' hw').1; subst w'
        have hwb' : ∃ v', g.toByteGraph.writes wS byte' v' := by
          rcases hconf' with ⟨⟨_, hwrS⟩, _⟩ | ⟨_, hwwS⟩
          · obtain ⟨op, hop, acc, hwr, _⟩ := hwrS
            simp only [ExecutionGraph.toByteGraph, hmr, Option.some.injEq] at hop; subst op
            cases hwr
          · exact hwwS
        obtain ⟨v', hww'⟩ := hwb'
        obtain ⟨op, hop, acc, hwr, hph'⟩ := hww'
        simp only [ExecutionGraph.toByteGraph, hmw, Option.some.injEq] at hop; subst op
        cases hwr
        change accW.atPhysical (memory p).layout byte' v' at hph'
        rw [shared_atPhysical_iff] at hph'
        obtain ⟨b', rfl, _⟩ := hph'
        exact hnc2 (hcause_all b')
      · exact hne ((huniq_wS w1 v1 hw1).1.trans (huniq_wS w2 v2 hw2).1.symm)
    have hlatest : ∀ source, g.toByteGraph.sourceExists byte source →
        source = .event wS ∨ g.toByteGraph.co byte source (.event wS) := by
      intro source hsrc
      cases source with
      | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte wS _ hwrite)
      | event other =>
        obtain ⟨vo, hwo⟩ := hsrc
        exact Or.inl (congrArg WriteSource.event (huniq_wS other vo hwo).1)
    exact ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
      laws.sources laws.values laws.writeBeforeRead
      rS wS byte (integerBytes 4 (ws j) b) (integerBytes 4 (vals j) b)
      hread huntainted hwrite (fun written hww => (huniq_wS wS written hww).2) (hcause_all b) hlatest
  -- Step 5: Consumer writes `expectedSum A p.kTiles` to `out[0]`, and Observer observes it
  have hsum_eq : wordSum ws p.kTiles = expectedSum A p.kTiles :=
    wordSum_eq_expectedSum A ws p.kTiles hpre.kBound hws_eq
  have hwOut_mem : storeGlobalU32Event tid1 p.outBase hpre.outNoWrap
      (consumerStoreInst s p.kTiles) (wordSum ws p.kTiles) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inl (by simp [fixedConsumerEvents]))))
  obtain ⟨wOut, hwOut⟩ := List.mem_iff_getElem?.mp hwOut_mem
  change g.event? wOut = some _ at hwOut
  intro b
  have hlay := memory_global_out p hpre.outNoWrap hpre.disjoint b.val b.isLt
  rw [e.observe_allocated geometry.launch.device (BitVec.ofNat 64 (p.outBase + b.val)) ⟨2, b.val⟩ hlay]
  obtain ⟨site, hs, hsp⟩ := List.mem_map.mp (e.domain.covers 0 (BitVec.ofNat 64 (p.outBase + b.val)) ⟨2, b.val⟩ hlay)
  have hobs_mem : observerEvent geometry.launch site (e.observed site.physical) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨site, hs, rfl⟩)))))
  obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hobs_mem
  change g.event? rid = some _ at her
  have hread : g.toByteGraph.reads rid ⟨2, b.val⟩ (e.observed ⟨2, b.val⟩) := by
    obtain ⟨op, acc, hm, hrd, hph⟩ := e.observer_reads_site site hs
    refine ⟨op, by simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her]; exact hm,
      acc, hrd, ?_⟩
    change acc.atPhysical (memory p).layout ⟨2, b.val⟩ (e.observed ⟨2, b.val⟩)
    change acc.atPhysical (memory p).layout site.physical (e.observed site.physical) at hph
    simpa only [hsp] using hph
  have hwrite : g.toByteGraph.writes wOut ⟨2, b.val⟩ (integerBytes 4 (expectedSum A p.kTiles) b) := by
    rw [← hsum_eq]
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hwOut,
        storeGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (globalU32Access p.outBase hpre.outNoWrap _).atPhysical (memory p).layout ⟨2, b.val⟩ _
    rw [globalOut_atPhysical_iff p hpre.outNoWrap hpre.disjoint]
    exact ⟨b, rfl, rfl⟩
  have hcause : w.cause (.single e) ⟨2, b.val⟩ wOut rid := by
    simpa only [hsp] using fixed_out_cause_to_observer (disjoint := hpre.disjoint) hev wOut rid site hs b hsp hwOut her
  have huniq_wOut : ∀ wid vw, g.toByteGraph.writes wid ⟨2, b.val⟩ vw →
      wid = wOut ∧ vw = integerBytes 4 (expectedSum A p.kTiles) b := by
    intro wid vw hw
    rcases fixed_writes_cases (disjoint := hpre.disjoint) hev wid ⟨2, b.val⟩ vw hw with
      ⟨_, _, _, hb, _, _⟩ | ⟨_, hb, _, _⟩ | ⟨bi, hb, hv, hew⟩
    · cases hb
    · cases hb
    · have hbeq : bi = b := Fin.ext (by injection hb with _ hoff; exact hoff.symm)
      subst hbeq
      have hid := hc.programPoints wid wOut ⟨thread tid1, consumerStoreInst s p.kTiles, 0, 0⟩
        (by simp [ExecutionGraph.programPoint, hew, storeGlobalU32Event, Event.programPoint, EventOrigin.programPoint])
        (by simp [g, ExecutionGraph.programPoint, hwOut, storeGlobalU32Event, Event.programPoint, EventOrigin.programPoint])
      exact ⟨hid, by rw [← hsum_eq]; exact hv⟩
  have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid ⟨2, b.val⟩ := by
    rintro (⟨w', vw', hw', ⟨byte', ⟨_, _, hconf'⟩, _, hnc2, _⟩, _⟩ | ⟨w1, w2, v1, v2, hw1, hw2, ⟨_, ⟨hne, _, _⟩, _, _, _⟩, _⟩)
    · have := (huniq_wOut w' vw' hw').1; subst w'
      have hrb' : ∃ v', g.toByteGraph.reads rid byte' v' := by
        rcases hconf' with ⟨⟨_, hwr⟩, _⟩ | ⟨hr, _⟩
        · obtain ⟨op, hop, acc, hwr', _⟩ := hwr
          simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, observerEvent, Event.memory?] at hop
          subst op; cases hwr'
        · exact hr
      obtain ⟨v', op, hop, acc, hrd, hph'⟩ := hrb'
      simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, observerEvent, Event.memory?] at hop
      subst op; cases hrd
      obtain ⟨hsp', _⟩ := observer_access_physical_unique (memory p).layout site _ byte' v'
        (e.domain.resolved site hs) hph'
      have hbeq' : byte' = ⟨2, b.val⟩ := hsp'.symm.trans hsp
      subst hbeq'
      exact hnc2 hcause
    · exact hne ((huniq_wOut w1 v1 hw1).1.trans (huniq_wOut w2 v2 hw2).1.symm)
  have hlatest : ∀ source, g.toByteGraph.sourceExists ⟨2, b.val⟩ source →
      source = .event wOut ∨ g.toByteGraph.co ⟨2, b.val⟩ source (.event wOut) := by
    intro source hsrc
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨2, b.val⟩ wOut _ hwrite)
    | event other =>
      obtain ⟨vo, hwo⟩ := hsrc
      exact Or.inl (congrArg WriteSource.event (huniq_wOut other vo hwo).1)
  exact ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
    laws.sources laws.values laws.writeBeforeRead
    rid wOut ⟨2, b.val⟩ (e.observed ⟨2, b.val⟩) (integerBytes 4 (expectedSum A p.kTiles) b)
    hread huntainted hwrite (fun written hww => (huniq_wOut wOut written hww).2) hcause hlatest

end Cutlass.Bug0018PipelineTail
