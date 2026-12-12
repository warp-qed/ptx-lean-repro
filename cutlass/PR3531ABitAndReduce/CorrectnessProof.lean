import Common.Proof.Execution.State.Observer
import Common.Proof.Relations.ReadWriteRaceRules
import cutlass.PR3531ABitAndReduce.TraceProof

namespace Cutlass.PR3531ABitAndReduce
open PTX.Model
set_option maxHeartbeats 400000

theorem access_atPhysical_iff {Byte : Type} (layout : Layout)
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

theorem globalInByte_atPhysical_iff (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (k : Nat) (hk : k < nBytes p.nBits) (b : Byte8) (byte : PhysicalByte) (v : SymbolicByte) :
    (globalInByteAccess p ptrNoWrap k hk b).atPhysical (memory p).layout byte v ↔
      byte = ⟨0, k⟩ ∧ v = .bits b := by
  rw [access_atPhysical_iff]
  have haddr : (BitVec.ofNat 64 (p.ptrPtr + k)).toNat = p.ptrPtr + k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨i, hlay, hv⟩
    fin_cases i
    simp only [globalInByteAccess, Footprint.byteAt, haddr, Nat.add_zero] at hlay hv
    rw [memory_global_inArr p ptrNoWrap k hk] at hlay
    exact ⟨(Option.some.inj hlay).symm, (hv.symm.trans (integerBytes1_eq b ⟨0, by decide⟩))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, integerBytes1_eq b ⟨0, Nat.zero_lt_one⟩⟩
    simp only [globalInByteAccess, Footprint.byteAt, haddr, Nat.add_zero]
    exact memory_global_inArr p ptrNoWrap k hk

theorem globalOutByte_atPhysical_iff (p : Params) (outNoWrap : p.outPtr + 1 ≤ 2^64)
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (b : Byte8) (byte : PhysicalByte) (v : SymbolicByte) :
    (globalOutByteAccess p outNoWrap b).atPhysical (memory p).layout byte v ↔
      byte = ⟨1, 0⟩ ∧ v = .bits b := by
  rw [access_atPhysical_iff]
  have haddr : (BitVec.ofNat 64 p.outPtr).toNat = p.outPtr := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨i, hlay, hv⟩
    fin_cases i
    simp only [globalOutByteAccess, Footprint.byteAt, haddr, Nat.add_zero] at hlay hv
    rw [memory_global_outRes p outNoWrap disjoint] at hlay
    exact ⟨(Option.some.inj hlay).symm, (hv.symm.trans (integerBytes1_eq b ⟨0, Nat.zero_lt_one⟩))⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, integerBytes1_eq b ⟨0, Nat.zero_lt_one⟩⟩
    simp only [globalOutByteAccess, Footprint.byteAt, haddr, Nat.add_zero]
    exact memory_global_outRes p outNoWrap disjoint

theorem paramPtr_atPhysical_iff (p : Params) (byte : PhysicalByte) (v : SymbolicByte) :
    (paramPtrAccess p).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 8, byte = ⟨2, i.val⟩ ∧ v = parameterByte p ⟨i.val, by omega⟩ := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    fin_cases i <;>
    · simp [paramPtrAccess, Footprint.byteAt, memory] at hlay
      subst hlay; refine ⟨⟨_, by decide⟩, rfl, ?_⟩
      simpa [paramPtrAccess, parameterByte] using hv.symm
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · fin_cases i <;> simp [paramPtrAccess, Footprint.byteAt, memory]
    · fin_cases i <;> simp [paramPtrAccess, parameterByte]

theorem paramN_atPhysical_iff (p : Params) (byte : PhysicalByte) (v : SymbolicByte) :
    (paramNAccess p).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 4, byte = ⟨2, 8 + i.val⟩ ∧ v = parameterByte p ⟨8 + i.val, by omega⟩ := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    refine ⟨i, ?_, ?_⟩
    · fin_cases i <;> (simp [paramNAccess, Footprint.byteAt, memory] at hlay; exact hlay.symm)
    · fin_cases i <;> (simpa [paramNAccess, parameterByte] using hv.symm)
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · fin_cases i <;> simp [paramNAccess, Footprint.byteAt, memory]
    · fin_cases i <;> simp [paramNAccess, parameterByte]

theorem paramOut_atPhysical_iff (p : Params) (byte : PhysicalByte) (v : SymbolicByte) :
    (paramOutAccess p).atPhysical (memory p).layout byte v ↔
      ∃ i : Fin 8, byte = ⟨2, 16 + i.val⟩ ∧ v = parameterByte p ⟨16 + i.val, by omega⟩ := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    refine ⟨i, ?_, ?_⟩
    · fin_cases i <;> (simp [paramOutAccess, Footprint.byteAt, memory] at hlay; exact hlay.symm)
    · fin_cases i <;> (simpa [paramOutAccess, parameterByte] using hv.symm)
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, ?_⟩
    · fin_cases i <;> simp [paramOutAccess, Footprint.byteAt, memory]
    · fin_cases i <;> simp [paramOutAccess, parameterByte]

/-! ### Helper Properties of `fixedLoopEvents` and `fixedEvents` -/

theorem fixedLoopEvents_mem_iff (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (readByte : Nat → Byte8) (m : Nat) (hm : m ≤ nBytes p.nBits) (ev : Event SymbolicByte) :
    ev ∈ fixedLoopEvents p ptrNoWrap readByte m ↔
      ∃ (k : Nat) (hk : k < m),
        ev = loadInByteEvent p ptrNoWrap k (by omega) (13 + 7 * k) (readByte k) := by
  induction m with
  | zero => simp [fixedLoopEvents]
  | succ m ih =>
    have hmk : m < nBytes p.nBits := by omega
    simp only [fixedLoopEvents, hmk, dite_true, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨m, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkm : k < m
      · exact Or.inl ⟨k, hkm, rfl⟩
      · have hkeq : k = m := by omega
        subst hkeq; exact Or.inr rfl

theorem fixedResultBool_eq_allBitsSet (N : Nat) (data : Nat → Byte8) :
    fixedResultBool N data = allBitsSet N data := by
  apply Bool.eq_iff_iff.mpr
  rw [allBitsSet_iff_full_and_tail]
  unfold fixedResultBool
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hfull, htail⟩
    refine ⟨hfull, fun hrem j hj => ?_⟩
    rw [ite_eq_right hrem] at htail
    have heq : (data (N / 8)).setWidth 32 &&& tailMask32 (N % 8) = tailMask32 (N % 8) :=
      beq_iff_eq.mp htail
    exact (tailMask32_eq_iff_low_bits (data (N / 8)) (N % 8) (by omega) (Nat.mod_lt N (by decide))).mp heq j hj
  · rintro ⟨hfull, htail⟩
    refine ⟨hfull, ?_⟩
    by_cases hrem : N % 8 = 0
    · simp [hrem]
    · rw [ite_eq_right hrem, beq_iff_eq]
      exact (tailMask32_eq_iff_low_bits (data (N / 8)) (N % 8) (by omega) (Nat.mod_lt N (by decide))).mpr (htail hrem)

/-! ### Complete Execution Extraction & Memory-Model Correctness -/

private theorem coord_eq_coord0 (c : ThreadCoord geometry) : c = coord0 := by
  rcases c with ⟨⟨⟨bx, hbx⟩, ⟨by_, hby⟩, ⟨bz, hbz⟩⟩, ⟨⟨tx, htx⟩, ⟨ty, hty⟩, ⟨tz, htz⟩⟩⟩
  simp only [geometry] at hbx hby hbz htx hty htz
  have : bx = 0 := by omega
  have : by_ = 0 := by omega
  have : bz = 0 := by omega
  have : tx = 0 := by omega
  have : ty = 0 := by omega
  have : tz = 0 := by omega
  subst_vars; rfl

theorem fixed_complete_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (data : Nat → Byte8) (hpre : Pre p initial data)
    (exec : ExecutionCandidate (fixedKernel p profile initial)) (hcomp : exec.Complete) :
    ∃ readByte : Nat → Byte8,
      exec.events = fixedEvents p hpre.ptrNoWrap hpre.outNoWrap readByte := by
  have hexit : (MachineState.run fixedProgram geometry coord0 profile (memory p)
      (exec.oracle coord0) (exec.steps coord0)).status = .exited := hcomp coord0
  obtain ⟨readByte, _, hev⟩ := fixed_run_backward p hpre.nBound hpre.ptrNoWrap hpre.outNoWrap
    hpre.disjoint profile (exec.oracle coord0) (exec.steps coord0) hexit
  refine ⟨readByte, ?_⟩
  have hall : geometry.threadCoords = [coord0] := by decide
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
    ExecutionCandidate.finalState, fixedKernel, hall,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact hev

private theorem graph_events_mem {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {readByte : Nat → Byte8} {ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64}
    {outNoWrap : p.outPtr + 1 ≤ 2^64}
    (hev : e.execution.events = fixedEvents p ptrNoWrap outNoWrap readByte) (ev : Event SymbolicByte) :
    ev ∈ (w.graph (.single e)).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      ev ∈ fixedEvents p ptrNoWrap outNoWrap readByte ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ e.observerEvents := by
  simp only [ConsistencyWitness.graph, ObservedExecution.toGraph,
    ObservedExecution.events, List.mem_append, List.mem_singleton]
  rw [hev]
  simp only [fixedKernel]
  tauto

private theorem fixed_writes_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {readByte : Nat → Byte8} {ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64}
    {outNoWrap : p.outPtr + 1 ≤ 2^64}
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (hev : e.execution.events = fixedEvents p ptrNoWrap outNoWrap readByte)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes id byte v) :
    byte = ⟨1, 0⟩ ∧
    v = .bits (if fixedResultBool p.nBits readByte then 1#8 else 0#8) ∧
    (w.graph (.single e)).event? id =
      some (storeOutByteEvent p outNoWrap (fixedStoreInst p.nBits)
        (if fixedResultBool p.nBits readByte then 1#8 else 0#8)) := by
  obtain ⟨op, hop, acc, hwr, hphys⟩ := hw
  cases hget : (w.graph (.single e)).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hget] at hop
  | some ev =>
    have hm : ev.memory? = some op := by
      simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hget] using hop
    have hmem : ev ∈ (w.graph (.single e)).events := List.mem_of_getElem? hget
    rw [graph_events_mem hev] at hmem
    rcases hmem with rfl | hfix | rfl | hobs
    · simp [Event.memory?] at hm
    · simp only [fixedEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with (((rfl | rfl | rfl | rfl) | hloop) | htail) | (rfl | rfl)
      · simp [startEvent, Event.memory?] at hm
      · simp [paramPtrEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [paramNEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [paramOutEvent, Event.memory?] at hm; subst hm; cases hwr
      · rw [fixedLoopEvents_mem_iff p ptrNoWrap readByte (p.nBits / 8) (by unfold nBytes; omega)] at hloop
        obtain ⟨k, _, rfl⟩ := hloop
        simp [loadInByteEvent, Event.memory?] at hm; subst hm; cases hwr
      · split_ifs at htail with hrem
        · cases htail
        · simp only [List.mem_singleton] at htail; subst htail
          simp [loadInByteEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [storeOutByteEvent, Event.memory?] at hm; subst hm; cases hwr
        have hp : (globalOutByteAccess p outNoWrap _).atPhysical (memory p).layout byte v := hphys
        rw [globalOutByte_atPhysical_iff p outNoWrap disjoint] at hp
        exact ⟨hp.1, hp.2, rfl⟩
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      obtain ⟨site, _, rfl⟩ := hobs
      simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem fixed_write_cause_to_observer {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness} {readByte : Nat → Byte8}
    {ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64} {outNoWrap : p.outPtr + 1 ≤ 2^64}
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (hev : e.execution.events = fixedEvents p ptrNoWrap outNoWrap readByte)
    (rid wid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (her : (w.graph (.single e)).event? rid = some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes wid site.physical written) :
    w.cause (.single e) site.physical wid rid := by
  let g := w.graph (.single e)
  obtain ⟨hbyte, _, hew⟩ := fixed_writes_cases disjoint hev wid site.physical written hw
  have hexit_mem : exitEvent (fixedExitInst p.nBits) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl (by simp [fixedEvents])))
  obtain ⟨exitId, hexit⟩ := List.mem_iff_getElem?.mp hexit_mem
  change g.event? exitId = some (exitEvent (fixedExitInst p.nBits)) at hexit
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
    Or.inl ⟨_, _, ⟨thread0, fixedExitInst p.nBits, 0, 0⟩, geometry.launch, hexit, hend,
      rfl, rfl, rfl, rfl, LaunchGeometry.threadId_launch geometry coord0⟩
  have hobs : g.completionSW endId rid :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, hend, her, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  let acc := globalOutByteAccess p outNoWrap (if fixedResultBool p.nBits readByte then 1#8 else 0#8)
  have hm : g.memory? wid = some ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩, none, some acc⟩ := by
    simp [g, ExecutionGraph.memory?, hew, storeOutByteEvent, Event.memory?, acc]
  let waddr : ByteAddress := ⟨.global 0, BitVec.ofNat 64 p.outPtr⟩
  have hlay : (memory p).layout waddr = some site.physical := by
    rw [hbyte]; exact memory_global_outRes p outNoWrap disjoint
  have hcont : acc.footprint.contains waddr := by
    have hmod : p.outPtr % 2^64 = p.outPtr := Nat.mod_eq_of_lt (by omega)
    simp only [acc, globalOutByteAccess, waddr, Footprint.contains, BitVec.toNat_ofNat, hmod]
    exact ⟨trivial, le_refl _, by omega⟩
  have hwaddr : g.accessesAddress wid waddr site.physical :=
    ⟨hlay, _, acc, hm, Or.inr rfl, hcont⟩
  have hpo : g.po wid exitId := by
    refine ⟨⟨thread0, fixedStoreInst p.nBits, 0, 0⟩, ⟨thread0, fixedExitInst p.nBits, 0, 0⟩,
      by simp [g, ExecutionGraph.programPoint, hew, storeOutByteEvent, Event.programPoint, EventOrigin.programPoint],
      by simp [ExecutionGraph.programPoint, hexit, exitEvent, Event.programPoint, EventOrigin.programPoint],
      rfl, Or.inl (by dsimp only; unfold fixedExitInst; omega)⟩
  have hord := g.completion_cause_from_exit w.barriers site.physical wid exitId endId rid
    waddr site.address .generic .generic hwaddr hraddr ⟨_, hm, rfl⟩ ⟨_, hr, rfl⟩
    (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical hord)

private theorem fixed_no_dataRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {readByte : Nat → Byte8} {ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64}
    {outNoWrap : p.outPtr + 1 ≤ 2^64}
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedEvents p ptrNoWrap outNoWrap readByte)
    (x y : Nat) :
    ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) x y := by
  let g := w.graph (.single e)
  intro hrace
  obtain ⟨byte, hconf, hnc1, hnc2, _⟩ := hrace
  have hwr_check : ∀ a b va, g.toByteGraph.writes a byte va →
      (∃ vb, g.toByteGraph.reads b byte vb ∨ g.toByteGraph.writes b byte vb) →
      a ≠ b → w.cause (.single e) byte a b := by
    intro a b va hwa hacc hab
    obtain ⟨rfl, _, hea⟩ := fixed_writes_cases disjoint hev a byte va hwa
    rcases hacc with ⟨vb, hrb | hwb⟩
    · obtain ⟨op, hop, acc, hrd, hph⟩ := hrb
      cases heb : g.event? b with
      | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, heb] at hop
      | some evb =>
        have hmb : evb.memory? = some op := by
          simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, heb] using hop
        have hmem : evb ∈ g.events := List.mem_of_getElem? heb
        rw [graph_events_mem hev] at hmem
        rcases hmem with rfl | hfix | rfl | hobs
        · simp [Event.memory?] at hmb
        · simp only [fixedEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hfix
          rcases hfix with (((rfl | rfl | rfl | rfl) | hloop) | htail) | (rfl | rfl)
          · simp [startEvent, Event.memory?] at hmb
          · simp [paramPtrEvent, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (paramPtrAccess p).atPhysical (memory p).layout ⟨1, 0⟩ vb := hph
            rw [paramPtr_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [paramNEvent, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (paramNAccess p).atPhysical (memory p).layout ⟨1, 0⟩ vb := hph
            rw [paramN_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · simp [paramOutEvent, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (paramOutAccess p).atPhysical (memory p).layout ⟨1, 0⟩ vb := hph
            rw [paramOut_atPhysical_iff] at hph'; obtain ⟨_, h, _⟩ := hph'; cases h
          · rw [fixedLoopEvents_mem_iff p ptrNoWrap readByte (p.nBits / 8) (by unfold nBytes; omega)] at hloop
            obtain ⟨k, hk, rfl⟩ := hloop
            simp [loadInByteEvent, Event.memory?] at hmb; subst hmb; cases hrd
            have hph' : (globalInByteAccess p ptrNoWrap k (by unfold nBytes; omega) (readByte k)).atPhysical
                (memory p).layout ⟨1, 0⟩ vb := hph
            rw [globalInByte_atPhysical_iff] at hph'; cases hph'.1
          · split_ifs at htail with hrem
            · cases htail
            · simp only [List.mem_singleton] at htail; subst htail
              simp [loadInByteEvent, Event.memory?] at hmb; subst hmb; cases hrd
              have hph' : (globalInByteAccess p ptrNoWrap (p.nBits / 8) (by unfold nBytes; omega)
                  (readByte (p.nBits / 8))).atPhysical (memory p).layout ⟨1, 0⟩ vb := hph
              rw [globalInByte_atPhysical_iff] at hph'; cases hph'.1
          · simp [storeOutByteEvent, Event.memory?] at hmb; subst hmb; cases hrd
          · simp [exitEvent, Event.memory?] at hmb
        · simp [Event.memory?] at hmb
        · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
          obtain ⟨site, hs, rfl⟩ := hobs
          simp [observerEvent, Event.memory?] at hmb; subst hmb; cases hrd
          have hres := e.domain.resolved site hs
          obtain ⟨hsp, _⟩ := observer_access_physical_unique (memory p).layout site
            (e.observed site.physical) ⟨1, 0⟩ vb hres hph
          have hwas : g.toByteGraph.writes a site.physical va := by simpa only [hsp] using hwa
          simpa only [hsp] using fixed_write_cause_to_observer disjoint hev b a site hs heb va hwas
    · obtain ⟨_, _, heb⟩ := fixed_writes_cases disjoint hev b ⟨1, 0⟩ vb hwb
      have heq := hc.programPoints a b ⟨thread0, fixedStoreInst p.nBits, 0, 0⟩
        (by simp [ExecutionGraph.programPoint, hea, storeOutByteEvent, Event.programPoint, EventOrigin.programPoint])
        (by simp [ExecutionGraph.programPoint, heb, storeOutByteEvent, Event.programPoint, EventOrigin.programPoint])
      exact False.elim (hab heq)
  rcases hconf with ⟨hne, _, (⟨⟨vx, hwx⟩, ⟨vy, hry⟩ | ⟨vy, hwy⟩⟩ | ⟨⟨vx, hrx⟩, ⟨vy, hwy⟩⟩)⟩
  · exact hnc1 (hwr_check x y vx hwx ⟨vy, Or.inl hry⟩ hne)
  · exact hnc1 (hwr_check x y vx hwx ⟨vy, Or.inr hwy⟩ hne)
  · exact hnc2 (hwr_check y x vy hwy ⟨vx, Or.inl hrx⟩ hne.symm)

private theorem fixed_noMixedSizeRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {readByte : Nat → Byte8} {ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64}
    {outNoWrap : p.outPtr + 1 ≤ 2^64}
    (disjoint : p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr)
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedEvents p ptrNoWrap outNoWrap readByte) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace (w.graph (.single e)).po (w.cause (.single e)) := by
  intro x y hrace
  exact False.elim (fixed_no_dataRace disjoint hc hev x y hrace)

private theorem fixed_input_eq {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {data : Nat → Byte8} {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness} {readByte : Nat → Byte8}
    (hpre : Pre p initial data) (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedEvents p hpre.ptrNoWrap hpre.outNoWrap readByte) :
    ∀ k, k < nBytes p.nBits → readByte k = data k := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.disjoint hc hev)
  intro k hk
  have hmem_f : ∃ inst, loadInByteEvent p hpre.ptrNoWrap k hk inst (readByte k) ∈
      fixedEvents p hpre.ptrNoWrap hpre.outNoWrap readByte := by
    by_cases hkl : k < p.nBits / 8
    · refine ⟨13 + 7 * k, ?_⟩
      simp only [fixedEvents, List.mem_append]
      left; left; right
      rw [fixedLoopEvents_mem_iff p hpre.ptrNoWrap readByte (p.nBits / 8) (by unfold nBytes; omega)]
      exact ⟨k, hkl, rfl⟩
    · have hrem : p.nBits % 8 ≠ 0 := by unfold nBytes at hk; omega
      have hkeq : k = p.nBits / 8 := by unfold nBytes at hk; omega
      subst hkeq
      refine ⟨fixedTailLoadInst p.nBits, ?_⟩
      simp [fixedEvents, hrem]
  obtain ⟨inst, hmem_f⟩ := hmem_f
  have hmem_g : loadInByteEvent p hpre.ptrNoWrap k hk inst (readByte k) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl hmem_f))
  obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
  change g.event? rid = some (loadInByteEvent p hpre.ptrNoWrap k hk inst (readByte k)) at her
  have hread : g.toByteGraph.reads rid ⟨0, k⟩ (.bits (readByte k)) := by
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her,
        loadInByteEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalInByteAccess p hpre.ptrNoWrap k hk (readByte k)).atPhysical (memory p).layout ⟨0, k⟩ _
    rw [globalInByte_atPhysical_iff]
    exact ⟨rfl, rfl⟩
  have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid ⟨0, k⟩ := by
    rintro (⟨w', _, _, hrace, _⟩ | ⟨w1, w2, _, _, _, _, hrace, _⟩)
    · exact fixed_no_dataRace hpre.disjoint hc hev rid w' hrace
    · exact fixed_no_dataRace hpre.disjoint hc hev w1 w2 hrace
  obtain ⟨src, hsrc_ex, hrf, _⟩ := laws.sources rid ⟨0, k⟩ ⟨_, hread⟩ huntainted
  have hval := laws.values rid ⟨0, k⟩ src (.bits (readByte k)) hread huntainted hrf
  cases src with
  | initial =>
    have hinit : initial ⟨0, k⟩ = .bits (readByte k) := hval
    have hpre_k := hpre.inputBytes k hk
    have : SymbolicByte.bits (readByte k) = .bits (data k) := hinit.symm.trans hpre_k
    injection this
  | event wid =>
    obtain ⟨hb, _, _⟩ := fixed_writes_cases hpre.disjoint hev wid ⟨0, k⟩ (.bits (readByte k)) hval
    cases hb

/-- Universal correctness for `fixedKernel` (`PR-3531-a`, post-PR #3531):
for arbitrary runtime bit count `p.nBits ≥ 1` (`p.nBits + 7 < 2^32`), arbitrary packed
byte input `data`, and every `MachineProfile`, every `Consistent`, `Complete` execution
writes `1` to `out[0]` iff all `p.nBits` bits are `1` (ignoring padding bits past `p.nBits`),
and `0` otherwise. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory) (data : Nat → Byte8)
    (hpre : Pre p initial data) (profile : MachineProfile)
    (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post p data e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  obtain ⟨readByte, hev⟩ := fixed_complete_events p profile initial data hpre e.execution hcomp
  have hrb := fixed_input_eq hpre hc hev
  -- Replace `readByte` with `data` inside `fixedResultBool`
  have hres_eq : fixedResultBool p.nBits readByte = allBitsSet p.nBits data := by
    have hfull : ∀ m, m ≤ p.nBits / 8 → fullBytesAllOnes readByte m = fullBytesAllOnes data m := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        simp only [fullBytesAllOnes, ih (by omega), hrb m (by unfold nBytes; omega)]
    rw [← fixedResultBool_eq_allBitsSet]
    unfold fixedResultBool
    rw [hfull (p.nBits / 8) (le_refl _)]
    by_cases hrem : p.nBits % 8 = 0
    · simp [hrem]
    · rw [ite_eq_right hrem, ite_eq_right hrem, hrb (p.nBits / 8) (by unfold nBytes; omega)]
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.disjoint hc hev)
  let outByte : Byte8 := if fixedResultBool p.nBits readByte then 1#8 else 0#8
  let byte : PhysicalByte := ⟨1, 0⟩
  let addr : ByteAddress := ⟨.global 0, BitVec.ofNat 64 p.outPtr⟩
  have hlay : (memory p).layout addr = some byte :=
    memory_global_outRes p hpre.outNoWrap hpre.disjoint
  have hcover := e.domain.covers geometry.launch.device addr.offset byte hlay
  obtain ⟨site, hs, hphys⟩ := List.mem_map.mp hcover
  have hmem_obs : observerEvent geometry.launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site, hs, rfl⟩
  have hmem_g : observerEvent geometry.launch site (e.observed site.physical) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inr hmem_obs)))
  obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
  change g.event? rid = some (observerEvent geometry.launch site (e.observed site.physical)) at her
  obtain ⟨op_r, acc_r, hm_r, hreadSlot, hphysRead⟩ := e.observer_reads_site site hs
  have hread : g.toByteGraph.reads rid byte (e.observed byte) := by
    refine ⟨op_r, ?_, acc_r, hreadSlot, ?_⟩
    · simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, Option.bind_some]
      exact hm_r
    · simp only [g, ExecutionGraph.toByteGraph]
      change acc_r.atPhysical (memory p).layout byte (e.observed byte)
      rw [← hphys]
      exact hphysRead
  have hmem_w : storeOutByteEvent p hpre.outNoWrap (fixedStoreInst p.nBits) outByte ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl (by simp [fixedEvents, outByte])))
  obtain ⟨wid, hew⟩ := List.mem_iff_getElem?.mp hmem_w
  change g.event? wid = some (storeOutByteEvent p hpre.outNoWrap (fixedStoreInst p.nBits) outByte) at hew
  have hwrite : g.toByteGraph.writes wid byte (.bits outByte) := by
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hew,
        storeOutByteEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalOutByteAccess p hpre.outNoWrap outByte).atPhysical (memory p).layout byte _
    rw [globalOutByte_atPhysical_iff p hpre.outNoWrap hpre.disjoint]
    exact ⟨rfl, rfl⟩
  have hunique : ∀ other written, g.toByteGraph.writes other byte written →
      other = wid ∧ written = .bits outByte := by
    intro other written hwo
    obtain ⟨_, hv, heo⟩ := fixed_writes_cases hpre.disjoint hev other byte written hwo
    exact ⟨hc.programPoints other wid ⟨thread0, fixedStoreInst p.nBits, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, heo, storeOutByteEvent, Event.programPoint, EventOrigin.programPoint])
      (by dsimp only [g] at hew; simp [ExecutionGraph.programPoint, hew, storeOutByteEvent, Event.programPoint, EventOrigin.programPoint]), hv⟩
  have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
    rintro (⟨w', _, _, hrace, _⟩ | ⟨w1, w2, _, _, _, _, hrace, _⟩)
    · exact fixed_no_dataRace hpre.disjoint hc hev rid w' hrace
    · exact fixed_no_dataRace hpre.disjoint hc hev w1 w2 hrace
  have hvis : w.cause (.single e) byte wid rid := by
    have hws : g.toByteGraph.writes wid site.physical (.bits outByte) := by
      simpa only [hphys] using hwrite
    have hc0 := fixed_write_cause_to_observer hpre.disjoint hev rid wid site hs her _ hws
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
    (.bits outByte) hread huntainted hwrite (fun written h => (hunique wid written h).2)
    hvis hlatest
  unfold Post
  rw [e.observe_allocated geometry.launch.device addr.offset byte hlay, hv]
  simp only [outByte, hres_eq]

end Cutlass.PR3531ABitAndReduce
