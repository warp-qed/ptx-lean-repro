import Common.Proof.Execution.State.Observer
import cutlass.Bug0050SparseSplitK.TraceProof

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Physical Address Decoding Helpers -/

theorem access_atPhysical_iff (layout : Layout) (acc : MemoryAccess SymbolicByte)
    (byte : PhysicalByte) (v : SymbolicByte) :
    acc.atPhysical layout byte v ↔
      ∃ i : Fin acc.footprint.size, layout (acc.footprint.byteAt i) = some byte ∧ acc.payload i = v := by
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

theorem param64_atPhysical_iff (p : Params) (slot : Fin 4) (byte : PhysicalByte) (v : SymbolicByte) :
    (param64Access p slot).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 8, byte = ⟨4, 8 * slot.val + i.val⟩ ∧ v = integerBytes 8 (param64Value p slot) i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    rw [param64_byte_resolves p slot i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, param64_byte_resolves p slot i, rfl⟩

theorem param32_atPhysical_iff (p : Params) (byte : PhysicalByte) (v : SymbolicByte) :
    (param32Access p).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨4, 32 + i.val⟩ ∧ v = integerBytes 4 (BitVec.ofNat 32 p.gemmKSize) i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    rw [param32_byte_resolves p i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, param32_byte_resolves p i, rfl⟩

theorem globalU32_byte_resolves (p : Params) (buf : Buffer) (elemIdx : Nat)
    (hElem : 4 * elemIdx + 4 ≤ buf.bytes)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hbound : p.base buf + 4 * elemIdx + 4 ≤ 2^64) (v : Word32) (i : Fin 4) :
    (memory p).layout ((globalU32Access p buf elemIdx hbound v).footprint.byteAt i) =
      some ⟨buf.alloc, 4 * elemIdx + i.val⟩ := by
  have hi := i.isLt
  have hmod : (p.base buf + 4 * elemIdx) % 2^64 = p.base buf + 4 * elemIdx := Nat.mod_eq_of_lt (by omega)
  have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * elemIdx)).toNat + i.val) =
      BitVec.ofNat 64 (p.base buf + (4 * elemIdx + i.val)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, hmod, Nat.add_assoc]
  simp only [globalU32Access, Footprint.byteAt]; rw [hadd]
  exact memory_global_buffer p noWrap disjoint buf (4 * elemIdx + i.val) (by omega)

theorem globalU32_atPhysical_iff (p : Params) (buf : Buffer) (elemIdx : Nat)
    (hElem : 4 * elemIdx + 4 ≤ buf.bytes)
    (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hbound : p.base buf + 4 * elemIdx + 4 ≤ 2^64) (v : Word32)
    (byte : PhysicalByte) (b : SymbolicByte) :
    (globalU32Access p buf elemIdx hbound v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 4, byte = ⟨buf.alloc, 4 * elemIdx + i.val⟩ ∧ b = integerBytes 4 v i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    rw [globalU32_byte_resolves p buf elemIdx hElem noWrap disjoint hbound v i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, globalU32_byte_resolves p buf elemIdx hElem noWrap disjoint hbound v i, rfl⟩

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
  have hlay' : layout site.address = some byte := hlay
  exact ⟨Option.some.inj (hres.symm.trans hlay'), hv⟩

/-! ### Per-CTA Complete Trace Extraction -/

structure ThreadTrace where
  m : Word32
  a0 : Word32
  a1 : Word32
  b0 : Word32
  b1 : Word32
  oldC : Word32

def ThreadTrace.part (t : ThreadTrace) : Word32 := t.a0 * t.b0 + t.a1 * t.b1

def fixedThreadEvents (p : Params) (noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64)
    (tr : Tid → ThreadTrace) (k : Tid) : List (Event SymbolicByte) :=
  threadEvents p 4#32 k (eIndex_lt16_fixed k) noWrap
    (tr k).m (tr k).a0 (tr k).a1 (tr k).b0 (tr k).b1 (tr k).oldC

theorem fixed_complete_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
    (hpre : Pre p initial A B E cInit)
    (exec : ExecutionCandidate (fixedKernel p profile initial)) (hcomp : exec.Complete) :
    ∃ tr : Tid → ThreadTrace,
      exec.events = fixedThreadEvents p hpre.noWrap tr 0 ++ fixedThreadEvents p hpre.noWrap tr 1 := by
  obtain ⟨m0, a00, a01, b00, b01, oldC0, hev0⟩ :=
    sparse_run_backward 4#32 (by decide) p hpre.gemmK hpre.noWrap hpre.aligned hpre.disjoint
      profile 0 (eIndex_lt16_fixed 0) (exec.oracle (coord 0)) (exec.steps (coord 0)) (hcomp (coord 0))
  obtain ⟨m1, a10, a11, b10, b11, oldC1, hev1⟩ :=
    sparse_run_backward 4#32 (by decide) p hpre.gemmK hpre.noWrap hpre.aligned hpre.disjoint
      profile 1 (eIndex_lt16_fixed 1) (exec.oracle (coord 1)) (exec.steps (coord 1)) (hcomp (coord 1))
  let tr : Tid → ThreadTrace := fun k =>
    if k = 0 then ⟨m0, a00, a01, b00, b01, oldC0⟩ else ⟨m1, a10, a11, b10, b11, oldC1⟩
  refine ⟨tr, ?_⟩
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
    ExecutionCandidate.finalState, fixedKernel, geometry_threadCoords,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (MachineState.run (sparseProgram 4#32) geometry (coord 0) profile (memory p) (exec.oracle (coord 0)) (exec.steps (coord 0))).events ++
    (MachineState.run (sparseProgram 4#32) geometry (coord 1) profile (memory p) (exec.oracle (coord 1)) (exec.steps (coord 1))).events = _
  rw [hev0, hev1]
  rfl

private theorem graph_events_mem {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {tr : Tid → ThreadTrace} {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (hev : e.execution.events = fixedThreadEvents p noWrap tr 0 ++ fixedThreadEvents p noWrap tr 1)
    (ev : Event SymbolicByte) :
    ev ∈ (w.graph (.single e)).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      (∃ k : Tid, ev ∈ fixedThreadEvents p noWrap tr k) ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ e.observerEvents := by
  simp only [ConsistencyWitness.graph, ObservedExecution.toGraph,
    ObservedExecution.events, List.mem_append, List.mem_singleton]
  rw [hev]
  simp only [fixedKernel, List.mem_append]
  constructor
  · rintro (((rfl | (h0 | h1)) | rfl) | hobs)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨0, h0⟩)
    · exact Or.inr (Or.inl ⟨1, h1⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr hobs))
  · rintro (rfl | ⟨k, hk⟩ | rfl | hobs)
    · exact Or.inl (Or.inl (Or.inl rfl))
    · fin_cases k
      · exact Or.inl (Or.inl (Or.inr (Or.inl hk)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr hk)))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr hobs

/-! ### Write Classification, Strong Atomic Pair, and Race Freedom -/

private theorem fixed_writes_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {tr : Tid → ThreadTrace} {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hev : e.execution.events = fixedThreadEvents p noWrap tr 0 ++ fixedThreadEvents p noWrap tr 1)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes id byte v) :
    ∃ (k : Tid) (i : Fin 4),
      byte = ⟨3, i.val⟩ ∧
      v = integerBytes 4 ((tr k).oldC + (tr k).part) i ∧
      (w.graph (.single e)).event? id =
        some (atomicCEvent p k (by have := noWrap .outC; simp [Buffer.bytes] at *; omega)
          (tr k).oldC (tr k).part) := by
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases hget : (w.graph (.single e)).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hget] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hget] using hop
    have hmem : ev ∈ (w.graph (.single e)).events := List.mem_of_getElem? hget
    rw [graph_events_mem hev] at hmem
    rcases hmem with rfl | ⟨k, hk⟩ | rfl | hobs
    · simp [Event.memory?] at hm
    · simp only [fixedThreadEvents, threadEvents, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [startEvent, Event.memory?] at hm
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param64Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [param32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hwr
      · simp [atomicCEvent, Event.memory?] at hm; subst hm; cases hwr
        have hph' : (globalU32Access p .outC 0 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega)
            ((tr k).oldC + (tr k).part)).atPhysical (memory p).layout byte v := hph
        rw [globalU32_atPhysical_iff p .outC 0 (by decide) noWrap disjoint] at hph'
        obtain ⟨i, hb, hv⟩ := hph'
        exact ⟨k, i, by simpa [Buffer.alloc] using hb, hv, rfl⟩
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      obtain ⟨_, _, rfl⟩ := hobs
      simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem atomic_events_strong {p : Params} {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (g : ExecutionGraph SymbolicByte) (k1 k2 : Tid) (o1 a1 o2 a2 : Word32) (x y : Nat)
    (hx : g.event? x = some (atomicCEvent p k1 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) o1 a1))
    (hy : g.event? y = some (atomicCEvent p k2 (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) o2 a2)) :
    g.toByteGraph.strong g.po x y := by
  have hnw : p.base .outC + 4 ≤ 2^64 := by have := noWrap .outC; simp [Buffer.bytes] at *; omega
  let mx : MemoryOperation SymbolicByte := ⟨.gpuThread (thread k1), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
    some (globalU32Access p .outC 0 (by omega) o1), some (globalU32Access p .outC 0 (by omega) (o1 + a1))⟩
  let my : MemoryOperation SymbolicByte := ⟨.gpuThread (thread k2), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
    some (globalU32Access p .outC 0 (by omega) o2), some (globalU32Access p .outC 0 (by omega) (o2 + a2))⟩
  refine ⟨mx, my, ?_, ?_, ?_, rfl, ?_⟩
  · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hx, atomicCEvent, Event.memory?, mx]
  · simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hy, atomicCEvent, Event.memory?, my]
  · refine Or.inr (Or.inr ⟨.gpu, .gpu, rfl, rfl, ?_, ?_⟩)
    · change (thread k1).cta.cluster.device = (thread k2).cta.cluster.device
      rw [thread_device k1, thread_device k2]
    · change (thread k2).cta.cluster.device = (thread k1).cta.cluster.device
      rw [thread_device k1, thread_device k2]
  · intro first last hf hl
    rcases hf with hr | hw <;> rcases hl with hr2 | hw2
    all_goals first
      | (have ha := Option.some.inj hr; have hb := Option.some.inj hr2; subst first; subst last; exact ⟨rfl, rfl, rfl⟩)
      | (have ha := Option.some.inj hr; have hb := Option.some.inj hw2; subst first; subst last; exact ⟨rfl, rfl, rfl⟩)
      | (have ha := Option.some.inj hw; have hb := Option.some.inj hr2; subst first; subst last; exact ⟨rfl, rfl, rfl⟩)
      | (have ha := Option.some.inj hw; have hb := Option.some.inj hw2; subst first; subst last; exact ⟨rfl, rfl, rfl⟩)

private theorem fixed_write_cause_to_observer {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness} {tr : Tid → ThreadTrace}
    {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hev : e.execution.events = fixedThreadEvents p noWrap tr 0 ++ fixedThreadEvents p noWrap tr 1)
    (rid wid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (her : (w.graph (.single e)).event? rid = some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes wid site.physical written) :
    w.cause (.single e) site.physical wid rid := by
  let g := w.graph (.single e)
  obtain ⟨k, i, hbyte, _, hew⟩ := fixed_writes_cases disjoint hev wid site.physical written hw
  have hexit_mem : exitEvent k ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨k, by simp [fixedThreadEvents, threadEvents]⟩))
  obtain ⟨exitId, hexit⟩ := List.mem_iff_getElem?.mp hexit_mem
  change g.event? exitId = some (exitEvent k) at hexit
  have hend_mem : (⟨.boundary geometry.launch, .boundary .kernelEnd⟩ : Event SymbolicByte) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨endId, hend⟩ := List.mem_iff_getElem?.mp hend_mem
  change g.event? endId = some ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ at hend
  have hr : g.memory? rid = some
      ⟨.observer geometry.launch, .load, ⟨.relaxed, some .sys, .generic⟩,
       some ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩, none⟩ := by
    simp [g, ExecutionGraph.memory?, her, observerEvent, Event.memory?]
  have hraddr : g.accessesAddress rid site.address site.physical :=
    ⟨e.domain.resolved site hs, _, ⟨singletonFootprint site.address, fun _ => e.observed site.physical⟩,
      hr, Or.inl rfl, by simp [singletonFootprint, Footprint.contains]⟩
  have hdone : g.completionSW exitId endId :=
    Or.inl ⟨_, _, ⟨thread k, 36, 0, 0⟩, geometry.launch, hexit, hend,
      rfl, rfl, rfl, rfl, thread_launch k⟩
  have hobs : g.completionSW endId rid :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, hend, her, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  have hnw : p.base .outC + 4 ≤ 2^64 := by have := noWrap .outC; simp [Buffer.bytes] at *; omega
  let wrAcc := globalU32Access p .outC 0 (by omega) ((tr k).oldC + (tr k).part)
  have hm : g.memory? wid = some ⟨.gpuThread (thread k), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
      some (globalU32Access p .outC 0 (by omega) (tr k).oldC), some wrAcc⟩ := by
    simp [g, ExecutionGraph.memory?, hew, atomicCEvent, Event.memory?, wrAcc]
  let waddr := wrAcc.footprint.byteAt i
  have hlay : (memory p).layout waddr = some site.physical := by
    rw [hbyte]
    simpa [Buffer.alloc] using globalU32_byte_resolves p .outC 0 (by decide) noWrap disjoint (by omega) _ i
  have hcont : wrAcc.footprint.contains waddr := by
    have hi := i.isLt
    have hmod1 : p.base .outC % 2^64 = p.base .outC := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (p.base .outC + i.val) % 2^64 = p.base .outC + i.val := Nat.mod_eq_of_lt (by omega)
    simp only [waddr, wrAcc, globalU32Access, Footprint.byteAt, Footprint.contains,
      BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero, hmod1, hmod2]
    exact ⟨trivial, by omega, by omega⟩
  have hwaddr : g.accessesAddress wid waddr site.physical :=
    ⟨hlay, _, wrAcc, hm, Or.inr rfl, hcont⟩
  have hpo : g.po wid exitId := by
    refine ⟨⟨thread k, 35, 0, 0⟩, ⟨thread k, 36, 0, 0⟩,
      by simp [g, ExecutionGraph.programPoint, hew, atomicCEvent, Event.programPoint, EventOrigin.programPoint],
      by simp [ExecutionGraph.programPoint, hexit, exitEvent, Event.programPoint, EventOrigin.programPoint],
      rfl, Or.inl (by dsimp only; omega)⟩
  have hord := g.completion_cause_from_exit w.barriers site.physical wid exitId endId rid
    waddr site.address .generic .generic hwaddr hraddr ⟨_, hm, rfl⟩ ⟨_, hr, rfl⟩
    (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical hord)

private theorem fixed_no_dataRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {tr : Tid → ThreadTrace} {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hev : e.execution.events = fixedThreadEvents p noWrap tr 0 ++ fixedThreadEvents p noWrap tr 1)
    (x y : Nat) :
    ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) x y := by
  let g := w.graph (.single e)
  intro hrace
  obtain ⟨byte, hconf, hnc1, hnc2, hns⟩ := hrace
  have hcheck : ∀ a b va, g.toByteGraph.writes a byte va →
      (∃ vb, g.toByteGraph.reads b byte vb ∨ g.toByteGraph.writes b byte vb) →
      w.cause (.single e) byte a b ∨ g.toByteGraph.strong g.po a b := by
    intro a b va hwa hacc
    obtain ⟨ka, ia, rfl, _, hea⟩ := fixed_writes_cases disjoint hev a byte va hwa
    rcases hacc with ⟨vb, hrb | hwb⟩
    · obtain ⟨op, hop, acc, hrd, hph⟩ := hrb
      cases heb : g.event? b with
      | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, heb] at hop
      | some evb =>
        have hmb : evb.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, heb] using hop
        have hmem : evb ∈ g.events := List.mem_of_getElem? heb
        rw [graph_events_mem hev] at hmem
        rcases hmem with rfl | ⟨kb, hkb⟩ | rfl | hobs
        · simp [Event.memory?] at hmb
        · simp only [fixedThreadEvents, threadEvents, List.mem_cons, List.not_mem_nil, or_false] at hkb
          rcases hkb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [startEvent, Event.memory?] at hmb
          · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (param64Access p ⟨0, by decide⟩).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (param64Access p ⟨1, by decide⟩).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (param64Access p ⟨2, by decide⟩).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [param64Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (param64Access p ⟨3, by decide⟩).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [param64_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [param32Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (param32Access p).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [param32_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [loadGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (globalU32Access p .inE (eIndex 4#32 kb) _ (tr kb).m).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [globalU32_atPhysical_iff p .inE (eIndex 4#32 kb) (by have := eIndex_lt16_fixed kb; simp [Buffer.bytes]; omega) noWrap disjoint] at hph'
            obtain ⟨_, h, _⟩ := hph'; simp [Buffer.alloc] at h
          · simp [loadGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (globalU32Access p .inA (2 * kb.val) _ (tr kb).a0).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [globalU32_atPhysical_iff p .inA (2 * kb.val) (by simp [Buffer.bytes]; omega) noWrap disjoint] at hph'
            obtain ⟨_, h, _⟩ := hph'; simp [Buffer.alloc] at h
          · simp [loadGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (globalU32Access p .inA (2 * kb.val + 1) _ (tr kb).a1).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [globalU32_atPhysical_iff p .inA (2 * kb.val + 1) (by simp [Buffer.bytes]; omega) noWrap disjoint] at hph'
            obtain ⟨_, h, _⟩ := hph'; simp [Buffer.alloc] at h
          · simp [loadGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (globalU32Access p .inB (4 * kb.val + (sel0 (tr kb).m).val) _ (tr kb).b0).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [globalU32_atPhysical_iff p .inB (4 * kb.val + (sel0 (tr kb).m).val) (by have := (sel0 (tr kb).m).isLt; simp [Buffer.bytes]; omega) noWrap disjoint] at hph'
            obtain ⟨_, h, _⟩ := hph'; simp [Buffer.alloc] at h
          · simp [loadGlobalU32Event, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (globalU32Access p .inB (4 * kb.val + (sel1 (tr kb).m).val) _ (tr kb).b1).atPhysical (memory p).layout ⟨3, ia.val⟩ vb := hph
            rw [globalU32_atPhysical_iff p .inB (4 * kb.val + (sel1 (tr kb).m).val) (by have := (sel1 (tr kb).m).isLt; simp [Buffer.bytes]; omega) noWrap disjoint] at hph'
            obtain ⟨_, h, _⟩ := hph'; simp [Buffer.alloc] at h
          · exact Or.inr (atomic_events_strong (noWrap := noWrap) g ka kb _ _ _ _ a b hea heb)
          · simp [exitEvent, Event.memory?] at hmb
        · simp [Event.memory?] at hmb
        · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
          obtain ⟨site, hs, rfl⟩ := hobs
          simp [observerEvent, Event.memory?] at hmb; subst hmb; cases hrd
          obtain ⟨hsp, _⟩ := observer_access_physical_unique (memory p).layout site
            (e.observed site.physical) ⟨3, ia.val⟩ vb (e.domain.resolved site hs) hph
          left
          have hwas : g.toByteGraph.writes a site.physical va := by simpa only [hsp] using hwa
          simpa only [hsp] using fixed_write_cause_to_observer disjoint hev b a site hs heb va hwas
    · obtain ⟨kb, _, _, _, heb⟩ := fixed_writes_cases disjoint hev b ⟨3, ia.val⟩ vb hwb
      exact Or.inr (atomic_events_strong (noWrap := noWrap) g ka kb _ _ _ _ a b hea heb)
  have hstrong_symm : ∀ a b, g.toByteGraph.strong g.po a b → g.toByteGraph.strong g.po b a := by
    intro a b ⟨ma, mb, hma, hmb, hms, hpx, hcov⟩
    refine ⟨mb, ma, hmb, hma, ?_, hpx.symm, fun f l hf hl =>
      have hc := hcov l f hl hf
      ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩⟩
    rcases hms with h | h | ⟨s1, s2, hs1, hs2, h12, h21⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨s2, s1, hs2, hs1, h21, h12⟩)
  rcases hconf with ⟨_, _, (⟨⟨vx, hwx⟩, ⟨vy, hry⟩ | ⟨vy, hwy⟩⟩ | ⟨⟨vx, hrx⟩, ⟨vy, hwy⟩⟩)⟩
  · rcases hcheck x y vx hwx ⟨vy, Or.inl hry⟩ with hc | hs
    · exact hnc1 hc
    · exact hns hs
  · rcases hcheck x y vx hwx ⟨vy, Or.inr hwy⟩ with hc | hs
    · exact hnc1 hc
    · exact hns hs
  · rcases hcheck y x vy hwy ⟨vx, Or.inl hrx⟩ with hc | hs
    · exact hnc2 hc
    · exact hns (hstrong_symm y x hs)

private theorem fixed_noMixedSizeRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {tr : Tid → ThreadTrace} {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (disjoint : ∀ b1 b2 : Buffer, b1 ≠ b2 →
      p.base b1 + b1.bytes ≤ p.base b2 ∨ p.base b2 + b2.bytes ≤ p.base b1)
    (hev : e.execution.events = fixedThreadEvents p noWrap tr 0 ++ fixedThreadEvents p noWrap tr 1) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace (w.graph (.single e)).po (w.cause (.single e)) := by
  intro x y hrace
  exact False.elim (fixed_no_dataRace disjoint hev x y hrace)

/-! ### Input Oracle Equality (`A`, `B`, `E` are Unwritten) -/

private theorem fixed_inputs_eq {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {A : Fin 4 → Word32} {B : Fin 8 → Word32} {E : Fin 16 → Word32} {cInit : Word32}
    (hpre : Pre p initial A B E cInit)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {tr : Tid → ThreadTrace}
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedThreadEvents p hpre.noWrap tr 0 ++ fixedThreadEvents p hpre.noWrap tr 1) :
    ∀ k : Tid, (tr k).part = slicePartial A B (E ⟨k.val, by omega⟩) k := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.disjoint hev)
  have hread_init : ∀ (k : Tid) (buf : Buffer) (hnotC : buf ≠ .outC) (elemIdx : Nat)
      (hElem : 4 * elemIdx + 4 ≤ buf.bytes) (inst : Nat) (v expected : Word32),
      loadGlobalU32Event p k buf elemIdx (by have := hpre.noWrap buf; omega) inst v ∈
        fixedThreadEvents p hpre.noWrap tr k →
      (∀ i : Fin 4, initial ⟨buf.alloc, 4 * elemIdx + i.val⟩ = integerBytes 4 expected i) →
      v = expected := by
    intro k buf hnotC elemIdx hElem inst v expected hmem_f hinit
    have hmem_g : loadGlobalU32Event p k buf elemIdx (by have := hpre.noWrap buf; omega) inst v ∈ g.events :=
      (graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨k, hmem_f⟩))
    obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
    change g.event? rid = some _ at her
    apply integerBytes_injective 4
    intro i
    let byte : PhysicalByte := ⟨buf.alloc, 4 * elemIdx + i.val⟩
    have hread : g.toByteGraph.reads rid byte (integerBytes 4 v i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her,
          loadGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
      change (globalU32Access p buf elemIdx _ v).atPhysical (memory p).layout byte _
      rw [globalU32_atPhysical_iff p buf elemIdx hElem hpre.noWrap hpre.disjoint]
      exact ⟨i, rfl, rfl⟩
    have hunwritten : ∀ wid vw, ¬ g.toByteGraph.writes wid byte vw := by
      intro wid vw hw
      obtain ⟨_, _, hb, _, _⟩ := fixed_writes_cases hpre.disjoint hev wid byte vw hw
      have halloc : buf.alloc = 3 := by simpa [byte] using congrArg PhysicalByte.allocation hb
      cases buf <;> simp [Buffer.alloc] at halloc
      exact hnotC rfl
    have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
      rintro (⟨w', vw', hw', _, _⟩ | ⟨w', _, vw', _, hw', _, _, _⟩)
      · exact hunwritten w' vw' hw'
      · exact hunwritten w' vw' hw'
    exact (ByteGraph.observer_value_of_no_write g.toByteGraph g.po (w.cause (.single e))
      laws.sources laws.values rid byte (integerBytes 4 v i) hread huntainted hunwritten).trans (hinit i)
  intro k
  have hm : (tr k).m = E ⟨k.val, by omega⟩ := by
    have hmem : loadGlobalU32Event p k .inE (eIndex 4#32 k)
        (by have := hpre.noWrap .inE; have := eIndex_lt16_fixed k; simp [Buffer.bytes] at *; omega) 14 (tr k).m ∈
        fixedThreadEvents p hpre.noWrap tr k := by
      simp [fixedThreadEvents, threadEvents]
    have hmem' : loadGlobalU32Event p k .inE k.val (by have := hpre.noWrap .inE; simp [Buffer.bytes] at *; omega) 14 (tr k).m ∈
        fixedThreadEvents p hpre.noWrap tr k := by
      simpa only [eIndex_fixed k] using hmem
    exact hread_init k .inE (by decide) k.val (by simp [Buffer.bytes]; omega) 14 (tr k).m (E ⟨k.val, by omega⟩)
      hmem' (hpre.inputE ⟨k.val, by omega⟩)
  have ha0 : (tr k).a0 = A ⟨2 * k.val, by omega⟩ :=
    hread_init k .inA (by decide) (2 * k.val) (by simp [Buffer.bytes]; omega) 21 (tr k).a0 (A ⟨2 * k.val, by omega⟩)
      (by simp [fixedThreadEvents, threadEvents]) (hpre.inputA ⟨2 * k.val, by omega⟩)
  have ha1 : (tr k).a1 = A ⟨2 * k.val + 1, by omega⟩ :=
    hread_init k .inA (by decide) (2 * k.val + 1) (by simp [Buffer.bytes]; omega) 22 (tr k).a1 (A ⟨2 * k.val + 1, by omega⟩)
      (by simp [fixedThreadEvents, threadEvents]) (hpre.inputA ⟨2 * k.val + 1, by omega⟩)
  have hb0 : (tr k).b0 = B ⟨4 * k.val + (sel0 (tr k).m).val, by have := (sel0 (tr k).m).isLt; omega⟩ :=
    hread_init k .inB (by decide) (4 * k.val + (sel0 (tr k).m).val)
      (by have := (sel0 (tr k).m).isLt; simp [Buffer.bytes]; omega) 27 (tr k).b0 _
      (by simp [fixedThreadEvents, threadEvents]) (hpre.inputB ⟨4 * k.val + (sel0 (tr k).m).val, by have := (sel0 (tr k).m).isLt; omega⟩)
  have hb1 : (tr k).b1 = B ⟨4 * k.val + (sel1 (tr k).m).val, by have := (sel1 (tr k).m).isLt; omega⟩ :=
    hread_init k .inB (by decide) (4 * k.val + (sel1 (tr k).m).val)
      (by have := (sel1 (tr k).m).isLt; simp [Buffer.bytes]; omega) 31 (tr k).b1 _
      (by simp [fixedThreadEvents, threadEvents]) (hpre.inputB ⟨4 * k.val + (sel1 (tr k).m).val, by have := (sel1 (tr k).m).isLt; omega⟩)
  unfold ThreadTrace.part slicePartial
  rw [ha0, ha1, hb0, hb1]
  simp only [hm]

/-! ### Inter-CTA Atomic RMW `co` Case Split & Universal Functional Correctness -/

private theorem atomic_event_rmw {p : Params} {noWrap : ∀ b : Buffer, p.base b + b.bytes ≤ 2^64}
    (g : ExecutionGraph SymbolicByte) (k : Tid) (o a : Word32) (id : Nat)
    (he : g.event? id = some (atomicCEvent p k (by have := noWrap .outC; simp [Buffer.bytes] at *; omega) o a)) :
    g.toByteGraph.rmw id := by
  have hnw : p.base .outC + 4 ≤ 2^64 := by have := noWrap .outC; simp [Buffer.bytes] at *; omega
  refine ⟨⟨.gpuThread (thread k), .atomic, ⟨.relaxed, some .gpu, .generic⟩,
      some (globalU32Access p .outC 0 (by omega) o), some (globalU32Access p .outC 0 (by omega) (o + a))⟩,
    ?_, Or.inl rfl, _, _, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
  simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, atomicCEvent, Event.memory?]

private theorem atomic_values_of_co {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {A : Fin 4 → Word32} {B : Fin 8 → Word32} {E : Fin 16 → Word32} {cInit : Word32}
    (hpre : Pre p initial A B E cInit)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {tr : Tid → ThreadTrace}
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedThreadEvents p hpre.noWrap tr 0 ++ fixedThreadEvents p hpre.noWrap tr 1)
    (kf kl : Tid) (hne : kf ≠ kl) (xf xl : Nat)
    (hxf : (w.graph (.single e)).event? xf = some (atomicCEvent p kf (by have := hpre.noWrap .outC; simp [Buffer.bytes] at *; omega) (tr kf).oldC (tr kf).part))
    (hxl : (w.graph (.single e)).event? xl = some (atomicCEvent p kl (by have := hpre.noWrap .outC; simp [Buffer.bytes] at *; omega) (tr kl).oldC (tr kl).part))
    (hco0 : (w.graph (.single e)).co ⟨3, 0⟩ (.event xf) (.event xl)) :
    (tr kf).oldC = cInit ∧
    (tr kl).oldC = cInit + (tr kf).part ∧
    (∀ i : Fin 4, (w.graph (.single e)).co ⟨3, i.val⟩ (.event xf) (.event xl)) := by
  let g := w.graph (.single e)
  have hnw : p.base .outC + 4 ≤ 2^64 := by have := hpre.noWrap .outC; simp [Buffer.bytes] at *; omega
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.disjoint hev)
  have hne_id : xf ≠ xl := by
    intro heq; subst heq
    have hinj := Option.some.inj (hxf.symm.trans hxl)
    have hpt := congrArg Event.programPoint hinj
    simp [atomicCEvent, Event.programPoint, EventOrigin.programPoint] at hpt
    exact hne (thread_injective hpt)
  have sff := atomic_events_strong (noWrap := hpre.noWrap) g kf kf _ _ _ _ xf xf hxf hxf
  have sll := atomic_events_strong (noWrap := hpre.noWrap) g kl kl _ _ _ _ xl xl hxl hxl
  have sfl := atomic_events_strong (noWrap := hpre.noWrap) g kf kl _ _ _ _ xf xl hxf hxl
  have slf := atomic_events_strong (noWrap := hpre.noWrap) g kl kf _ _ _ _ xl xf hxl hxf
  have hrf_reads : ∀ (k : Tid) (id : Nat),
      g.event? id = some (atomicCEvent p k hnw (tr k).oldC (tr k).part) →
      ∀ i : Fin 4, g.toByteGraph.reads id ⟨3, i.val⟩ (integerBytes 4 (tr k).oldC i) := by
    intro k id hid i
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hid, atomicCEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalU32Access p .outC 0 (by omega) (tr k).oldC).atPhysical (memory p).layout ⟨3, i.val⟩ _
    rw [globalU32_atPhysical_iff p .outC 0 (by decide) hpre.noWrap hpre.disjoint]
    exact ⟨i, by simp [Buffer.alloc], rfl⟩
  have hrf_writes : ∀ (k : Tid) (id : Nat),
      g.event? id = some (atomicCEvent p k hnw (tr k).oldC (tr k).part) →
      ∀ i : Fin 4, g.toByteGraph.writes id ⟨3, i.val⟩ (integerBytes 4 ((tr k).oldC + (tr k).part) i) := by
    intro k id hid i
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hid, atomicCEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalU32Access p .outC 0 (by omega) ((tr k).oldC + (tr k).part)).atPhysical (memory p).layout ⟨3, i.val⟩ _
    rw [globalU32_atPhysical_iff p .outC 0 (by decide) hpre.noWrap hpre.disjoint]
    exact ⟨i, by simp [Buffer.alloc], rfl⟩
  have rxf := hrf_reads kf xf hxf
  have rxl := hrf_reads kl xl hxl
  have wxf := hrf_writes kf xf hxf
  have wxl := hrf_writes kl xl hxl
  have hco_all : ∀ i : Fin 4, g.co ⟨3, i.val⟩ (.event xf) (.event xl) := by
    intro i
    rcases laws.coherenceComparability ⟨3, i.val⟩ xf xl _ _ hne_id (wxf i) (wxl i) sfl with h | h
    · exact h
    · exact False.elim (ByteGraph.strong_communication_two_cycle_forbidden g.toByteGraph g.po
        laws.scPerLocation xf xl sfl slf ⟨⟨3, 0⟩, Or.inr (Or.inl hco0)⟩ ⟨⟨3, i.val⟩, Or.inr (Or.inl h)⟩)
  have hsrc_cases : ∀ (i : Fin 4) (s : WriteSource),
      g.toByteGraph.sourceExists ⟨3, i.val⟩ s → s = .initial ∨ s = .event xf ∨ s = .event xl := by
    intro i s hs
    cases s with
    | initial => exact Or.inl rfl
    | event wid =>
      obtain ⟨v, hw⟩ := hs
      obtain ⟨kw, _, _, _, hew⟩ := fixed_writes_cases hpre.disjoint hev wid ⟨3, i.val⟩ v hw
      have hkw : kw = kf ∨ kw = kl := by fin_cases kw <;> fin_cases kf <;> fin_cases kl <;> simp_all
      rcases hkw with hkf | hkl
      · subst hkf; right; left; congr 1
        exact hc.programPoints wid xf ⟨thread kw, 35, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hxf, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
      · subst hkl; right; right; congr 1
        exact hc.programPoints wid xl ⟨thread kw, 35, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hxl, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
  have huntainted : ∀ (k : Tid) (id : Nat) (i : Fin 4),
      g.event? id = some (atomicCEvent p k hnw (tr k).oldC (tr k).part) →
      ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) id ⟨3, i.val⟩ := by
    intro k id i hid ht
    rcases ht with ⟨w', vw', _, hrace, _⟩ | ⟨w1, w2, v1, v2, _, _, hrace, _⟩
    · exact fixed_no_dataRace hpre.disjoint hev id w' hrace
    · exact fixed_no_dataRace hpre.disjoint hev w1 w2 hrace
  have noSelfF := ByteGraph.rmw_cannot_read_own_write g.toByteGraph g.po laws.scPerLocation xf sff
  have noSelfL := ByteGraph.rmw_cannot_read_own_write g.toByteGraph g.po laws.scPerLocation xl sll
  have noBack : ∀ i : Fin 4, ¬ g.rf ⟨3, i.val⟩ (.event xl) xf := by
    intro i hrf
    exact ByteGraph.strong_communication_two_cycle_forbidden g.toByteGraph g.po laws.scPerLocation
      xf xl sfl slf ⟨⟨3, 0⟩, Or.inr (Or.inl hco0)⟩ ⟨⟨3, i.val⟩, Or.inl hrf⟩
  have holdF : (tr kf).oldC = cInit := by
    apply integerBytes_injective 4
    intro i
    have hu := huntainted kf xf i hxf
    obtain ⟨src, hs, hrf, _⟩ := laws.sources xf ⟨3, i.val⟩ ⟨_, rxf i⟩ hu
    rcases hsrc_cases i src hs with rfl | rfl | rfl
    · have hv := laws.values xf ⟨3, i.val⟩ .initial (integerBytes 4 (tr kf).oldC i) (rxf i) hu hrf
      exact hv.symm.trans (hpre.inputC i)
    · exact False.elim (noSelfF ⟨3, i.val⟩ hrf)
    · exact False.elim (noBack i hrf)
  have noInitL : ∀ i : Fin 4, ¬ g.rf ⟨3, i.val⟩ .initial xl := by
    intro i
    exact laws.rmw xl xf ⟨3, 0⟩ ⟨3, i.val⟩ .initial
      (atomic_event_rmw (noWrap := hpre.noWrap) g kl _ _ xl hxl) slf ⟨_, wxl 0⟩ ⟨_, wxf 0⟩ hco0 ⟨_, wxf i⟩
      (laws.coherenceStructure.2.2.2 ⟨3, i.val⟩ xf _ (wxf i))
  have holdL : (tr kl).oldC = cInit + (tr kf).part := by
    apply integerBytes_injective 4
    intro i
    have hu := huntainted kl xl i hxl
    obtain ⟨src, hs, hrf, _⟩ := laws.sources xl ⟨3, i.val⟩ ⟨_, rxl i⟩ hu
    rcases hsrc_cases i src hs with rfl | rfl | rfl
    · exact False.elim (noInitL i hrf)
    · have hv := laws.values xl ⟨3, i.val⟩ (.event xf) (integerBytes 4 (tr kl).oldC i) (rxl i) hu hrf
      obtain ⟨kw, j, hbyte, hval, hew⟩ := fixed_writes_cases hpre.disjoint hev xf ⟨3, i.val⟩ (integerBytes 4 (tr kl).oldC i) hv
      have hkf : kw = kf := by
        have hinj := Option.some.inj (hew.symm.trans hxf)
        have hpt := congrArg Event.programPoint hinj
        simp [atomicCEvent, Event.programPoint, EventOrigin.programPoint] at hpt
        exact thread_injective hpt
      subst hkf
      have hj : j = i := Fin.ext (by injection hbyte with _ hoff; exact hoff.symm)
      subst hj
      rw [holdF] at hval
      exact hval
    · exact False.elim (noSelfL ⟨3, i.val⟩ hrf)
  exact ⟨holdF, holdL, hco_all⟩

/-- Universal functional correctness of `fixedKernel` (`BUG-0050`, post-PR #3625):
for every valid 4-byte aligned disjoint layout with `gemm_k_size = 16`, arbitrary inputs `(A, B, E, cInit)`,
and arbitrary `MachineProfile`, every `Consistent`, `Complete` execution observes the exact 2:4 sparse
Split-K sum `cInit + slicePartial(0) + slicePartial(1)` in `C[0]`, invariant under inter-CTA atomic RMW ordering. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory)
    (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
    (hpre : Pre p initial A B E cInit) (profile : MachineProfile)
    (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post A B E cInit e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  obtain ⟨tr, hev⟩ := fixed_complete_events p profile initial A B E cInit hpre e.execution hcomp
  have hparts := fixed_inputs_eq hpre hc hev
  let g := w.graph (.single e)
  have hnw : p.base .outC + 4 ≤ 2^64 := by have := hpre.noWrap .outC; simp [Buffer.bytes] at *; omega
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.disjoint hev)
  have hatom_mem : ∀ k : Tid, atomicCEvent p k hnw (tr k).oldC (tr k).part ∈ g.events := by
    intro k
    exact (graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨k, by simp [fixedThreadEvents, threadEvents, ThreadTrace.part]⟩))
  obtain ⟨x0, hx0⟩ := List.mem_iff_getElem?.mp (hatom_mem 0)
  obtain ⟨x1, hx1⟩ := List.mem_iff_getElem?.mp (hatom_mem 1)
  change g.event? x0 = some _ at hx0
  change g.event? x1 = some _ at hx1
  have hne01 : (0 : Tid) ≠ 1 := by decide
  have hne_id : x0 ≠ x1 := by
    intro heq; subst heq
    have hinj := Option.some.inj (hx0.symm.trans hx1)
    have hpt := congrArg Event.programPoint hinj
    simp [atomicCEvent, Event.programPoint, EventOrigin.programPoint] at hpt
    exact hne01 (thread_injective hpt)
  have hwx : ∀ (k : Tid) (id : Nat),
      g.event? id = some (atomicCEvent p k hnw (tr k).oldC (tr k).part) →
      ∀ i : Fin 4, g.toByteGraph.writes id ⟨3, i.val⟩ (integerBytes 4 ((tr k).oldC + (tr k).part) i) := by
    intro k id hid i
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hid, atomicCEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalU32Access p .outC 0 (by omega) ((tr k).oldC + (tr k).part)).atPhysical (memory p).layout ⟨3, i.val⟩ _
    rw [globalU32_atPhysical_iff p .outC 0 (by decide) hpre.noWrap hpre.disjoint]
    exact ⟨i, by simp [Buffer.alloc], rfl⟩
  have s01 := atomic_events_strong (noWrap := hpre.noWrap) g 0 1 _ _ _ _ x0 x1 hx0 hx1
  have horder : ∃ (kf kl : Tid) (xf xl : Nat), kf ≠ kl ∧
      g.event? xf = some (atomicCEvent p kf hnw (tr kf).oldC (tr kf).part) ∧
      g.event? xl = some (atomicCEvent p kl hnw (tr kl).oldC (tr kl).part) ∧
      (∀ i : Fin 4, g.co ⟨3, i.val⟩ (.event xf) (.event xl)) ∧
      (tr kl).oldC + (tr kl).part = expectedC A B E cInit := by
    rcases laws.coherenceComparability ⟨3, 0⟩ x0 x1 _ _ hne_id (hwx 0 x0 hx0 0) (hwx 1 x1 hx1 0) s01 with h01 | h10
    · obtain ⟨_, hold1, hco⟩ := atomic_values_of_co hpre hc hev 0 1 hne01 x0 x1 hx0 hx1 h01
      refine ⟨0, 1, x0, x1, hne01, hx0, hx1, hco, ?_⟩
      rw [hold1, hparts 0, hparts 1]; rfl
    · obtain ⟨_, hold0, hco⟩ := atomic_values_of_co hpre hc hev 1 0 hne01.symm x1 x0 hx1 hx0 h10
      refine ⟨1, 0, x1, x0, hne01.symm, hx1, hx0, hco, ?_⟩
      rw [hold0, hparts 0, hparts 1]
      unfold expectedC
      rw [BitVec.add_assoc, BitVec.add_comm (slicePartial A B _ 1), ← BitVec.add_assoc]
      rfl
  obtain ⟨kf, kl, xf, xl, hnefl, hxf, hxl, hco_all, hfinal_eq⟩ := horder
  intro i
  have hlay : (memory p).layout ⟨.global 0, BitVec.ofNat 64 (p.base .outC + i.val)⟩ = some ⟨3, i.val⟩ := by
    simpa [Buffer.alloc] using memory_global_buffer p hpre.noWrap hpre.disjoint .outC i.val i.isLt
  have hobs := e.observe_allocated geometry.launch.device (BitVec.ofNat 64 (p.base .outC + i.val)) ⟨3, i.val⟩ hlay
  rw [hobs]
  have hcover := e.domain.covers 0 (BitVec.ofNat 64 (p.base .outC + i.val)) ⟨3, i.val⟩ hlay
  obtain ⟨site, hs, hsp⟩ := List.mem_map.mp hcover
  have hmem_obs : observerEvent geometry.launch site (e.observed site.physical) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨site, hs, rfl⟩))))
  obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_obs
  change g.event? rid = some _ at her
  have hread : g.toByteGraph.reads rid ⟨3, i.val⟩ (e.observed ⟨3, i.val⟩) := by
    obtain ⟨op, acc, hm, hrd, hph⟩ := e.observer_reads_site site hs
    refine ⟨op, ?_, acc, hrd, ?_⟩
    · simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her]; exact hm
    · change acc.atPhysical (memory p).layout ⟨3, i.val⟩ (e.observed ⟨3, i.val⟩)
      change acc.atPhysical (memory p).layout site.physical (e.observed site.physical) at hph
      simpa only [hsp] using hph
  have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid ⟨3, i.val⟩ := by
    rintro (⟨w', vw', _, hrace, _⟩ | ⟨w1, w2, v1, v2, _, _, hrace, _⟩)
    · exact fixed_no_dataRace hpre.disjoint hev rid w' hrace
    · exact fixed_no_dataRace hpre.disjoint hev w1 w2 hrace
  have hwr_last : g.toByteGraph.writes xl ⟨3, i.val⟩ (integerBytes 4 (expectedC A B E cInit) i) := by
    rw [← hfinal_eq]; exact hwx kl xl hxl i
  have hcause : w.cause (.single e) ⟨3, i.val⟩ xl rid := by
    have hws : g.toByteGraph.writes xl site.physical (integerBytes 4 (expectedC A B E cInit) i) := by
      simpa only [hsp] using hwr_last
    simpa only [hsp] using fixed_write_cause_to_observer hpre.disjoint hev rid xl site hs her _ hws
  have hwr_val : ∀ written, g.toByteGraph.writes xl ⟨3, i.val⟩ written →
      written = integerBytes 4 (expectedC A B E cInit) i := by
    intro written hww
    obtain ⟨kw, j, hb, hv, hew⟩ := fixed_writes_cases hpre.disjoint hev xl ⟨3, i.val⟩ written hww
    have hkw : kw = kl := by
      have hinj := Option.some.inj (hew.symm.trans hxl)
      have hpt := congrArg Event.programPoint hinj
      simp [atomicCEvent, Event.programPoint, EventOrigin.programPoint] at hpt
      exact thread_injective hpt
    subst hkw
    have hj : j = i := Fin.ext (by injection hb with _ hoff; exact hoff.symm)
    subst hj
    rw [hfinal_eq] at hv; exact hv
  have hlatest : ∀ source, g.toByteGraph.sourceExists ⟨3, i.val⟩ source →
      source = .event xl ∨ g.toByteGraph.co ⟨3, i.val⟩ source (.event xl) := by
    intro source hsrc
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 ⟨3, i.val⟩ xl _ hwr_last)
    | event other =>
      obtain ⟨vo, hwo⟩ := hsrc
      obtain ⟨kw, _, _, _, hew⟩ := fixed_writes_cases hpre.disjoint hev other ⟨3, i.val⟩ vo hwo
      have hkw : kw = kf ∨ kw = kl := by fin_cases kw <;> fin_cases kf <;> fin_cases kl <;> simp_all
      rcases hkw with hkf | hkl
      · subst hkf; right
        have heq := hc.programPoints other xf ⟨thread kw, 35, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hxf, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
        subst heq; exact hco_all i
      · subst hkl; left; congr 1
        exact hc.programPoints other xl ⟨thread kw, 35, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hew, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hxl, atomicCEvent, Event.programPoint, EventOrigin.programPoint])
  exact ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause (.single e))
    laws.sources laws.values laws.writeBeforeRead
    rid xl ⟨3, i.val⟩ (e.observed ⟨3, i.val⟩) (integerBytes 4 (expectedC A B E cInit) i)
    hread huntainted hwr_last hwr_val hcause hlatest

end Cutlass.Bug0050SparseSplitK
