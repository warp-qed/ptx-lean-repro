import Common.Proof.Execution.State.Observer
import Common.Proof.Relations.ReadWriteRaceRules
import cutlass.Bug0065Umul128.TraceProof

namespace Cutlass.Bug0065Umul128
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

theorem global_atPhysical_iff (p : Params)
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (buf : Buffer) (v : Word64) (byte : PhysicalByte) (b : SymbolicByte) :
    (globalAccess p buf (noWrap buf) v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 8, byte = ⟨buf.alloc, i.val⟩ ∧ b = integerBytes 8 v i := by
  rw [access_atPhysical_iff]
  have hb := noWrap buf
  have hmod : p.base buf % 2^64 = p.base buf := Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨i, hlay, hv⟩
    have hi : i.val < 8 := i.isLt
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf)).toNat + i.val) =
        BitVec.ofNat 64 (p.base buf + i.val) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, hmod]
    simp only [globalAccess, Footprint.byteAt] at hlay
    rw [hadd, memory_global_buffer p noWrap disjoint buf i.val hi] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    have hi : i.val < 8 := i.isLt
    refine ⟨i, ?_, rfl⟩
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf)).toNat + i.val) =
        BitVec.ofNat 64 (p.base buf + i.val) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, hmod]
    simp only [globalAccess, Footprint.byteAt]
    rw [hadd]
    exact memory_global_buffer p noWrap disjoint buf i.val hi

theorem param_atPhysical_iff (p : Params) (slot : Fin 4) (v : Word64)
    (byte : PhysicalByte) (b : SymbolicByte) :
    (paramAccess slot v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 8, byte = ⟨4, 8 * slot.val + i.val⟩ ∧ b = integerBytes 8 v i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hv⟩
    rw [param_byte_resolves p slot v i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hv.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, param_byte_resolves p slot v i, rfl⟩

private theorem graph_events_mem {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {va vb : Word64} {noWrap : ∀ b, p.base b + 8 ≤ 2^64}
    (hev : e.execution.events = fixedEvents p noWrap va vb) (ev : Event SymbolicByte) :
    ev ∈ (w.graph (.single e)).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      ev ∈ fixedEvents p noWrap va vb ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ e.observerEvents := by
  simp only [ConsistencyWitness.graph, ObservedExecution.toGraph,
    ObservedExecution.events, List.mem_append, List.mem_singleton]
  rw [hev]
  simp only [fixedKernel]
  tauto

private theorem fixed_writes_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {va vb : Word64}
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hev : e.execution.events = fixedEvents p noWrap va vb)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes id byte v) :
    (∃ i : Fin 8, byte = ⟨2, i.val⟩ ∧ v = integerBytes 8 (fixedUmul128 va vb).1 i ∧
      (w.graph (.single e)).event? id = some (storeGlobalEvent p .outLo (noWrap .outLo) 33 (fixedUmul128 va vb).1)) ∨
    (∃ i : Fin 8, byte = ⟨3, i.val⟩ ∧ v = integerBytes 8 (fixedUmul128 va vb).2 i ∧
      (w.graph (.single e)).event? id = some (storeGlobalEvent p .outHi (noWrap .outHi) 34 (fixedUmul128 va vb).2)) := by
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
    · simp only [fixedEvents, List.mem_cons, List.not_mem_nil, or_false] at hfix
      rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [startEvent, Event.memory?] at hm
      · simp [paramEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [paramEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [paramEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [paramEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [loadGlobalEvent, Event.memory?] at hm; subst hm; cases hwr
      · simp [storeGlobalEvent, Event.memory?] at hm; subst hm; cases hwr
        have hp : (globalAccess p .outLo (noWrap .outLo) (fixedUmul128 va vb).1).atPhysical (memory p).layout byte v := hphys
        rw [global_atPhysical_iff p noWrap disjoint .outLo] at hp
        obtain ⟨i, hb, hv⟩ := hp
        exact Or.inl ⟨i, hb, hv, rfl⟩
      · simp [storeGlobalEvent, Event.memory?] at hm; subst hm; cases hwr
        have hp : (globalAccess p .outHi (noWrap .outHi) (fixedUmul128 va vb).2).atPhysical (memory p).layout byte v := hphys
        rw [global_atPhysical_iff p noWrap disjoint .outHi] at hp
        obtain ⟨i, hb, hv⟩ := hp
        exact Or.inr ⟨i, hb, hv, rfl⟩
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
      obtain ⟨site, _, rfl⟩ := hobs
      simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem fixed_write_cause_to_observer {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {e : ObservedExecution (fixedKernel p profile initial)}
    {w : ConsistencyWitness} {va vb : Word64}
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hev : e.execution.events = fixedEvents p noWrap va vb)
    (rid wid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (her : (w.graph (.single e)).event? rid = some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes wid site.physical written) :
    w.cause (.single e) site.physical wid rid := by
  let g := w.graph (.single e)
  have hexit_mem : exitEvent 35 ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl (by simp [fixedEvents])))
  obtain ⟨exitId, hexit⟩ := List.mem_iff_getElem?.mp hexit_mem
  change g.event? exitId = some (exitEvent 35) at hexit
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
    Or.inl ⟨_, _, ⟨thread0, 35, 0, 0⟩, geometry.launch, hexit, hend, rfl, rfl, rfl, rfl,
      LaunchGeometry.threadId_launch geometry coord0⟩
  have hobs : g.completionSW endId rid :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, hend, her, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  have hdo : ∀ (buf : Buffer) (inst : Nat) (val : Word64) (hlt : inst < 35) (i : Fin 8),
      site.physical = ⟨buf.alloc, i.val⟩ →
      g.event? wid = some (storeGlobalEvent p buf (noWrap buf) inst val) →
      w.cause (.single e) site.physical wid rid := by
    intro buf inst val hlt i hphys hew
    have hm : g.memory? wid = some ⟨.gpuThread thread0, .store, ⟨.weak, none, .generic⟩,
        none, some (globalAccess p buf (noWrap buf) val)⟩ := by
      simp [g, ExecutionGraph.memory?, hew, storeGlobalEvent, Event.memory?]
    let waddr := (globalAccess p buf (noWrap buf) val).footprint.byteAt i
    have hlay : (memory p).layout waddr = some site.physical := by
      rw [hphys]
      have hb := noWrap buf
      have hmod : p.base buf % 2^64 = p.base buf := Nat.mod_eq_of_lt (by omega)
      have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf)).toNat + i.val) =
          BitVec.ofNat 64 (p.base buf + i.val) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod]
      simp only [waddr, globalAccess, Footprint.byteAt]; rw [hadd]
      exact memory_global_buffer p noWrap disjoint buf i.val i.isLt
    have hcont : (globalAccess p buf (noWrap buf) val).footprint.contains waddr := by
      have hb := noWrap buf; have hi := i.isLt
      have hmod : p.base buf % 2^64 = p.base buf := Nat.mod_eq_of_lt (by omega)
      have hmod2 : (p.base buf + i.val) % 2^64 = p.base buf + i.val := Nat.mod_eq_of_lt (by omega)
      simp only [waddr, globalAccess, Footprint.byteAt, Footprint.contains, BitVec.toNat_ofNat, hmod, hmod2]
      exact ⟨trivial, by omega, by omega⟩
    have hwaddr : g.accessesAddress wid waddr site.physical :=
      ⟨hlay, _, globalAccess p buf (noWrap buf) val, hm, Or.inr rfl, hcont⟩
    have hpo : g.po wid exitId := by
      refine ⟨⟨thread0, inst, 0, 0⟩, ⟨thread0, 35, 0, 0⟩, ?_, ?_, rfl, Or.inl hlt⟩
      · simp [g, ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint]
      · simp [ExecutionGraph.programPoint, hexit, exitEvent, Event.programPoint, EventOrigin.programPoint]
    have hord := g.completion_cause_from_exit w.barriers site.physical wid exitId endId rid
      waddr site.address .generic .generic hwaddr hraddr ⟨_, hm, rfl⟩ ⟨_, hr, rfl⟩
      (by decide) hpo hdone hobs
    exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
      (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical hord)
  rcases fixed_writes_cases noWrap disjoint hev wid site.physical written hw with
    ⟨i, hphys, _, hew⟩ | ⟨i, hphys, _, hew⟩
  · exact hdo .outLo 33 (fixedUmul128 va vb).1 (by decide) i hphys hew
  · exact hdo .outHi 34 (fixedUmul128 va vb).2 (by decide) i hphys hew

private theorem fixed_no_dataRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {va vb : Word64}
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedEvents p noWrap va vb)
    (a b : Nat) :
    ¬ (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) a b := by
  let g := w.graph (.single e)
  intro hrace
  obtain ⟨byte, hconf, hnotc, hnotc', _⟩ := hrace
  have hsingle : ∀ wid other vw,
      g.toByteGraph.writes wid byte vw →
      (∃ v, g.toByteGraph.reads other byte v ∨ g.toByteGraph.writes other byte v) →
      wid ≠ other →
      w.cause (.single e) byte wid other := by
    intro wid other vw hw hacc hne
    have hwr_w := fixed_writes_cases noWrap disjoint hev wid byte vw hw
    have hbyte_out : byte.allocation = 2 ∨ byte.allocation = 3 := by
      rcases hwr_w with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hacc_mem : ∃ op, g.memory? other = some op ∧
        ((∃ acc v, op.read = some acc ∧ acc.atPhysical (memory p).layout byte v) ∨
         (∃ acc v, op.write = some acc ∧ acc.atPhysical (memory p).layout byte v)) := by
      rcases hacc with ⟨v, hro | hwo⟩
      · obtain ⟨op, hop, acc, hra, hph⟩ := hro; exact ⟨op, hop, Or.inl ⟨acc, v, hra, hph⟩⟩
      · obtain ⟨op, hop, acc, hwa, hph⟩ := hwo; exact ⟨op, hop, Or.inr ⟨acc, v, hwa, hph⟩⟩
    obtain ⟨op, hop, hro_or_wo⟩ := hacc_mem
    cases hget : g.event? other with
    | none => simp [ExecutionGraph.memory?, hget] at hop
    | some ev =>
      have hm : ev.memory? = some op := by simpa [ExecutionGraph.memory?, hget] using hop
      have hmem : ev ∈ g.events := List.mem_of_getElem? hget
      rw [graph_events_mem hev] at hmem
      rcases hmem with rfl | hfix | rfl | hobs
      · simp [Event.memory?] at hm
      · simp only [fixedEvents, List.mem_cons, List.not_mem_nil, or_false] at hfix
        rcases hfix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp [startEvent, Event.memory?] at hm
        · simp [paramEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
          · cases h1; rw [param_atPhysical_iff] at hph; obtain ⟨_, rfl, _⟩ := hph; simp at hbyte_out
          · cases h1
        · simp [paramEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
          · cases h1; rw [param_atPhysical_iff] at hph; obtain ⟨_, rfl, _⟩ := hph; simp at hbyte_out
          · cases h1
        · simp [paramEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
          · cases h1; rw [param_atPhysical_iff] at hph; obtain ⟨_, rfl, _⟩ := hph; simp at hbyte_out
          · cases h1
        · simp [paramEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
          · cases h1; rw [param_atPhysical_iff] at hph; obtain ⟨_, rfl, _⟩ := hph; simp at hbyte_out
          · cases h1
        · simp [loadGlobalEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
          · cases h1; rw [global_atPhysical_iff p noWrap disjoint .inA] at hph
            obtain ⟨_, rfl, _⟩ := hph; simp [Buffer.alloc] at hbyte_out
          · cases h1
        · simp [loadGlobalEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
          · cases h1; rw [global_atPhysical_iff p noWrap disjoint .inB] at hph
            obtain ⟨_, rfl, _⟩ := hph; simp [Buffer.alloc] at hbyte_out
          · cases h1
        · simp [storeGlobalEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, _, h1, _⟩ | ⟨_, v, h1, hph⟩
          · cases h1
          · cases h1; rw [global_atPhysical_iff p noWrap disjoint .outLo] at hph
            obtain ⟨_, rfl, _⟩ := hph
            rcases hwr_w with ⟨_, _, _, hew⟩ | ⟨_, hb, _, _⟩
            · exact False.elim (hne (hc.programPoints wid other ⟨thread0, 33, 0, 0⟩
                (by simp [ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])
                (by simp [g, ExecutionGraph.programPoint, hget, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])))
            · simp [Buffer.alloc] at hb
        · simp [storeGlobalEvent, Event.memory?] at hm; subst hm
          rcases hro_or_wo with ⟨_, _, h1, _⟩ | ⟨_, v, h1, hph⟩
          · cases h1
          · cases h1; rw [global_atPhysical_iff p noWrap disjoint .outHi] at hph
            obtain ⟨_, rfl, _⟩ := hph
            rcases hwr_w with ⟨_, hb, _, _⟩ | ⟨_, _, _, hew⟩
            · simp [Buffer.alloc] at hb
            · exact False.elim (hne (hc.programPoints wid other ⟨thread0, 34, 0, 0⟩
                (by simp [ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])
                (by simp [g, ExecutionGraph.programPoint, hget, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])))
        · simp [exitEvent, Event.memory?] at hm
      · simp [Event.memory?] at hm
      · simp only [ObservedExecution.observerEvents, List.mem_map] at hobs
        obtain ⟨site, hs, rfl⟩ := hobs
        simp [observerEvent, Event.memory?] at hm; subst hm
        rcases hro_or_wo with ⟨_, v, h1, hph⟩ | ⟨_, _, h1, _⟩
        · cases h1
          have hpu := observer_access_physical_unique (memory p).layout site (e.observed site.physical)
            byte v (e.domain.resolved site hs) hph
          rw [hpu.1] at hw ⊢
          exact fixed_write_cause_to_observer noWrap disjoint hev other wid site hs hget vw hw
        · cases h1
  rcases hconf with ⟨hne, _, (⟨⟨v1, hw1⟩, ⟨v2, hr2⟩ | ⟨v2, hw2⟩⟩ | ⟨⟨v1, hr1⟩, ⟨v2, hw2⟩⟩)⟩
  · exact hnotc (hsingle a b v1 hw1 ⟨v2, Or.inl hr2⟩ hne)
  · exact hnotc (hsingle a b v1 hw1 ⟨v2, Or.inr hw2⟩ hne)
  · exact hnotc' (hsingle b a v2 hw2 ⟨v1, Or.inl hr1⟩ hne.symm)

private theorem fixed_noMixedSizeRace {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {va vb : Word64}
    (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedEvents p noWrap va vb) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace
      (w.graph (.single e)).po (w.cause (.single e)) := by
  intro a b hrace
  exact False.elim (fixed_no_dataRace noWrap disjoint hc hev a b hrace)

private theorem fixed_input_eq {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {a b : Word64} (hpre : Pre p initial a b)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {va vb : Word64}
    (hc : CandidateConstraints (.single e) w)
    (hev : e.execution.events = fixedEvents p hpre.noWrap va vb) :
    va = a ∧ vb = b := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.noWrap hpre.disjoint hc hev)
  have hread_init : ∀ (buf : Buffer) (hbuf : buf = .inA ∨ buf = .inB) (inst : Nat) (v expected : Word64),
      loadGlobalEvent p buf (hpre.noWrap buf) inst v ∈ fixedEvents p hpre.noWrap va vb →
      (∀ i : Fin 8, initial ⟨buf.alloc, i.val⟩ = integerBytes 8 expected i) →
      v = expected := by
    intro buf hbuf inst v expected hmem_f hinit
    have hmem_g : loadGlobalEvent p buf (hpre.noWrap buf) inst v ∈ g.events :=
      (graph_events_mem hev _).mpr (Or.inr (Or.inl hmem_f))
    obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
    change g.event? rid = some (loadGlobalEvent p buf (hpre.noWrap buf) inst v) at her
    apply integerBytes_injective 8
    intro i
    let byte : PhysicalByte := ⟨buf.alloc, i.val⟩
    have hread : g.toByteGraph.reads rid byte (integerBytes 8 v i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, loadGlobalEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (globalAccess p buf (hpre.noWrap buf) v).atPhysical (memory p).layout byte _
      rw [global_atPhysical_iff p hpre.noWrap hpre.disjoint buf]
      exact ⟨i, rfl, rfl⟩
    have hunwritten : ∀ wid vw, ¬ g.toByteGraph.writes wid byte vw := by
      intro wid vw hw
      rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev wid byte vw hw with
        ⟨_, hb, _, _⟩ | ⟨_, hb, _, _⟩
      · rcases hbuf with rfl | rfl <;> simp [byte, Buffer.alloc] at hb
      · rcases hbuf with rfl | rfl <;> simp [byte, Buffer.alloc] at hb
    have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
      rintro (⟨w', vw', hw', _, _⟩ | ⟨w', _, vw', _, hw', _, _, _⟩)
      · exact hunwritten w' vw' hw'
      · exact hunwritten w' vw' hw'
    have hv := ByteGraph.observer_value_of_no_write g.toByteGraph g.po (w.cause (.single e))
      laws.sources laws.values rid byte (integerBytes 8 v i) hread huntainted hunwritten
    exact hv.trans (hinit i)
  exact ⟨hread_init .inA (Or.inl rfl) 9 va a (by simp [fixedEvents]) hpre.inputA,
         hread_init .inB (Or.inr rfl) 10 vb b (by simp [fixedEvents]) hpre.inputB⟩

/-- Universal 128-bit functional correctness of `fixedKernel` (`BUG-0065` after PR #3520):
for every valid input layout, arbitrary total initial memory, and arbitrary 64-bit operands `(a, b)`,
every `Consistent`, `Complete` execution observes the exact 128-bit product `hi * 2^64 + lo = a * b`. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory) (a b : Word64)
    (hpre : Pre p initial a b) (profile : MachineProfile)
    (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post a b e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  obtain ⟨va, vb, hev⟩ := fixed_complete_events p profile initial a b hpre e.execution hcomp
  obtain ⟨hva, hvb⟩ := fixed_input_eq hpre hc hev
  rw [hva, hvb] at hev
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.noWrap hpre.disjoint hc hev)
  have observeBuf : ∀ (buf : Buffer) (inst : Nat) (outVal : Word64),
      ((buf = .outLo ∧ inst = 33 ∧ outVal = (fixedUmul128 a b).1) ∨
       (buf = .outHi ∧ inst = 34 ∧ outVal = (fixedUmul128 a b).2)) →
      ∀ i : Fin 8, e.observe ⟨buf.alloc, i.val⟩ = integerBytes 8 outVal i := by
    intro buf inst outVal hspec i
    have hmem_f : storeGlobalEvent p buf (hpre.noWrap buf) inst outVal ∈ fixedEvents p hpre.noWrap a b := by
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [fixedEvents]
    let byte : PhysicalByte := ⟨buf.alloc, i.val⟩
    let addr : ByteAddress := ⟨.global 0, BitVec.ofNat 64 (p.base buf + i.val)⟩
    have hlay : (memory p).layout addr = some byte :=
      memory_global_buffer p hpre.noWrap hpre.disjoint buf i.val i.isLt
    have hcover := e.domain.covers geometry.launch.device addr.offset byte hlay
    obtain ⟨site, hs, hphys⟩ := List.mem_map.mp hcover
    have hmem_obs : observerEvent geometry.launch site (e.observed site.physical) ∈ e.observerEvents :=
      List.mem_map.mpr ⟨site, hs, rfl⟩
    have hmem_g : observerEvent geometry.launch site (e.observed site.physical) ∈ g.events :=
      (graph_events_mem hev _).mpr (Or.inr (Or.inr (Or.inr hmem_obs)))
    obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem_g
    change (w.graph (.single e)).event? rid = some (observerEvent geometry.launch site (e.observed site.physical)) at her
    obtain ⟨op_r, acc_r, hm_r, hreadSlot, hphysRead⟩ := e.observer_reads_site site hs
    have hread : g.toByteGraph.reads rid byte (e.observed byte) := by
      refine ⟨op_r, ?_, acc_r, hreadSlot, ?_⟩
      · simp only [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, Option.bind_some]
        exact hm_r
      · simp only [g, ExecutionGraph.toByteGraph]
        change acc_r.atPhysical (memory p).layout byte (e.observed byte)
        rw [← hphys]
        exact hphysRead
    have hmem_w : storeGlobalEvent p buf (hpre.noWrap buf) inst outVal ∈ g.events :=
      (graph_events_mem hev _).mpr (Or.inr (Or.inl hmem_f))
    obtain ⟨wid, hew⟩ := List.mem_iff_getElem?.mp hmem_w
    change (w.graph (.single e)).event? wid = some (storeGlobalEvent p buf (hpre.noWrap buf) inst outVal) at hew
    have hwrite : g.toByteGraph.writes wid byte (integerBytes 8 outVal i) := by
      refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hew, storeGlobalEvent, Event.memory?]; rfl,
        _, rfl, ?_⟩
      change (globalAccess p buf (hpre.noWrap buf) outVal).atPhysical (memory p).layout byte _
      rw [global_atPhysical_iff p hpre.noWrap hpre.disjoint buf]
      exact ⟨i, rfl, rfl⟩
    have hunique : ∀ other written, g.toByteGraph.writes other byte written →
        other = wid ∧ written = integerBytes 8 outVal i := by
      intro other written hwo
      rcases fixed_writes_cases hpre.noWrap hpre.disjoint hev other byte written hwo with
        ⟨j, hb, hv, heo⟩ | ⟨j, hb, hv, heo⟩
      · rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hj : j = i := Fin.ext (by simpa [byte] using (congrArg PhysicalByte.offset hb).symm)
          subst hj
          exact ⟨hc.programPoints other wid ⟨thread0, 33, 0, 0⟩
            (by simp [ExecutionGraph.programPoint, heo, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])
            (by simp [ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint]), hv⟩
        · simp [byte, Buffer.alloc] at hb
      · rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · simp [byte, Buffer.alloc] at hb
        · have hj : j = i := Fin.ext (by simpa [byte] using (congrArg PhysicalByte.offset hb).symm)
          subst hj
          exact ⟨hc.programPoints other wid ⟨thread0, 34, 0, 0⟩
            (by simp [ExecutionGraph.programPoint, heo, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])
            (by simp [ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint]), hv⟩
    have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
      rintro (⟨w', _, _, hrace, _⟩ | ⟨w1, w2, _, _, _, _, hrace, _⟩)
      · exact fixed_no_dataRace hpre.noWrap hpre.disjoint hc hev rid w' hrace
      · exact fixed_no_dataRace hpre.noWrap hpre.disjoint hc hev w1 w2 hrace
    have hvis : w.cause (.single e) byte wid rid := by
      have hws : g.toByteGraph.writes wid site.physical (integerBytes 8 outVal i) := by
        simpa only [hphys] using hwrite
      have hc0 := fixed_write_cause_to_observer hpre.noWrap hpre.disjoint hev rid wid site hs her _ hws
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
      (integerBytes 8 outVal i) hread huntainted hwrite (fun written h => (hunique wid written h).2)
      hvis hlatest
    exact (e.observe_allocated geometry.launch.device addr.offset byte hlay).trans hv
  refine ⟨(fixedUmul128 a b).1, (fixedUmul128 a b).2, fixedUmul128_spec a b, ?_, ?_⟩
  · exact observeBuf .outLo 33 (fixedUmul128 a b).1 (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact observeBuf .outHi 34 (fixedUmul128 a b).2 (Or.inr ⟨rfl, rfl, rfl⟩)

#print axioms fixed_universal_correctness

end Cutlass.Bug0065Umul128
