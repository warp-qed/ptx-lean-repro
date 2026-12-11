import Common.Proof.Execution.State.Observer
import Common.Proof.Relations.ReadWriteRaceRules
import cutlass.Bug0024RmsNormOffset.TraceProof

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model
set_option maxHeartbeats 400000

private def otherLane (l : Lane) : Lane :=
  ⟨1 - l.val, by have := l.isLt; omega⟩

private theorem thread_injective {b1 b2 : Cta} {l1 l2 : Lane}
    (h : thread b1 l1 = thread b2 l2) : b1 = b2 ∧ l1 = l2 := by
  fin_cases b1 <;> fin_cases b2 <;> fin_cases l1 <;> fin_cases l2 <;>
    simp [thread, geometry, coord, LaunchGeometry.threadId, Coord3.linear] at h ⊢

private theorem thread_mem_geometry (b : Cta) (l : Lane) :
    thread b l ∈ geometry.threads := by
  fin_cases b <;> fin_cases l <;> decide

private theorem thread_sameWarp (b : Cta) (l1 l2 : Lane) :
    ExecutionGraph.sameWarpThreads (thread b l1) (thread b l2) := by
  fin_cases b <;> fin_cases l1 <;> fin_cases l2 <;> exact ⟨rfl, rfl⟩

private theorem shfl_control_includes_cta (b : Cta) (l : Lane) :
    (⟨1, 31, 3⟩ : ShuffleControl).includes (thread b l).lane := by
  fin_cases b <;> fin_cases l <;>
    (change (3#32).getLsbD _ = true; decide)

private theorem shfl_bfly_partner (b : Cta) (l : Lane) :
    (shufflePartner .butterfly (thread b l).lane ⟨1, 31, 3⟩).1 =
      (thread b (otherLane l)).lane := by
  fin_cases b <;> fin_cases l <;> decide

private theorem threadOutput_eq_rmsNorm (x : Cta → Lane → ℝ) (b : Cta) (l : Lane) :
    threadOutput (x b l) (x b (otherLane l) * x b (otherLane l)) =
      rmsNormVal (x b ⟨0, by decide⟩) (x b ⟨1, by decide⟩) (x b l) := by
  fin_cases l
  · simp only [threadOutput, rmsNormVal, otherLane]; push_cast; rfl
  · simp only [threadOutput, rmsNormVal, otherLane]; push_cast
    change x b ⟨1, _⟩ * (Real.sqrt ((x b ⟨1, _⟩ * x b ⟨1, _⟩ + x b ⟨0, _⟩ * x b ⟨0, _⟩) * (1 / 2) + 1))⁻¹ =
      x b ⟨1, _⟩ * (Real.sqrt ((x b ⟨0, _⟩ * x b ⟨0, _⟩ + x b ⟨1, _⟩ * x b ⟨1, _⟩) * (1 / 2) + 1))⁻¹
    rw [add_comm (x b ⟨1, _⟩ * x b ⟨1, _⟩)]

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
    (buf : Buffer) (l : Lane) (v : ℝ) (byte : PhysicalByte) (b : SymbolicByte) :
    (globalAccessF32 p buf l (noWrap buf) v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 4, byte = ⟨buf.alloc, 4 * l.val + i.val⟩ ∧ b = realBytes .f32 v i := by
  rw [access_atPhysical_iff]
  have hb := noWrap buf; have hl := l.isLt
  have hmod : (p.base buf + 4 * l.val) % 2^64 = p.base buf + 4 * l.val := Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨i, hlay, hval⟩
    have hi : i.val < 4 := i.isLt
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * l.val)).toNat + i.val) =
        BitVec.ofNat 64 (p.base buf + (4 * l.val + i.val)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod, Nat.add_assoc]
    simp only [globalAccessF32, Footprint.byteAt] at hlay
    rw [hadd, memory_global_buffer p noWrap disjoint buf (4 * l.val + i.val) (by omega)] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hval.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨i, ?_, rfl⟩
    have hi : i.val < 4 := i.isLt
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base buf + 4 * l.val)).toNat + i.val) =
        BitVec.ofNat 64 (p.base buf + (4 * l.val + i.val)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod, Nat.add_assoc]
    simp only [globalAccessF32, Footprint.byteAt]
    rw [hadd]
    exact memory_global_buffer p noWrap disjoint buf (4 * l.val + i.val) (by omega)

theorem param64_atPhysical_iff (p : Params) (off : Nat) (hoff : off + 8 ≤ 24)
    (v : BitVec 64) (byte : PhysicalByte) (b : SymbolicByte) :
    (paramAccess64 off hoff v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 8, byte = ⟨4, off + i.val⟩ ∧ b = integerBytes 8 v i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hval⟩
    rw [param64_byte_resolves p off hoff v i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hval.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, param64_byte_resolves p off hoff v i, rfl⟩

theorem param32_atPhysical_iff (p : Params) (off : Nat) (hoff : off + 4 ≤ 24)
    (v : BitVec 32) (byte : PhysicalByte) (b : SymbolicByte) :
    (paramAccess32 off hoff v).atPhysical (memory p).layout byte b ↔
      ∃ i : Fin 4, byte = ⟨4, off + i.val⟩ ∧ b = integerBytes 4 v i := by
  rw [access_atPhysical_iff]
  constructor
  · rintro ⟨i, hlay, hval⟩
    rw [param32_byte_resolves p off hoff v i] at hlay
    exact ⟨i, (Option.some.inj hlay).symm, hval.symm⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨i, param32_byte_resolves p off hoff v i, rfl⟩

private theorem fixed_complete_events (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (x : Cta → Lane → ℝ) (hpre : Pre p initial x)
    (E : ExecutionCandidate (fixedKernel p profile initial)) (hcomp : E.Complete) :
    ∃ (val partnerSq : Cta → Lane → ℝ) (outScalar : Cta → Lane → Scalar),
      (∀ b l, MachineState.real .f32 (outScalar b l) = .ok (partnerSq b l)) ∧
      (∀ b l, E.threadEvents (coord b l) =
        fixedThreadEventsGen p hpre.noWrap b l (val b l) (outScalar b l) (partnerSq b l)) := by
  have h1 : ∀ b l, ∃ val partnerSq outScalar,
      MachineState.real .f32 outScalar = .ok partnerSq ∧
      E.threadEvents (coord b l) = fixedThreadEventsGen p hpre.noWrap b l val outScalar partnerSq := by
    intro b l
    exact fixed_run_backward p profile b l (E.oracle (coord b l)) (E.steps (coord b l))
      hpre.noWrap hpre.strideNoWrap hpre.aligned hpre.disjoint (hcomp (coord b l))
  choose val h2 using h1
  choose partnerSq h3 using h2
  choose outScalar hreal hev using h3
  exact ⟨val, partnerSq, outScalar, hreal, hev⟩

private theorem graph_events_mem {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {noWrap : ∀ buf, p.base buf + 8 ≤ 2^64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l))
    (ev : Event SymbolicByte) :
    ev ∈ (w.graph (.single e)).events ↔
      ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩ ∨
      (∃ b l, ev ∈ fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l)) ∨
      ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩ ∨
      ev ∈ e.observerEvents := by
  have hexec : ev ∈ e.execution.events ↔
      ∃ b l, ev ∈ fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l) := by
    simp only [ExecutionCandidate.events, fixedKernel, geometry_threadCoords, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_append]
    change ev ∈ e.execution.threadEvents (coord ⟨0, by decide⟩ ⟨0, by decide⟩) ∨
      ev ∈ e.execution.threadEvents (coord ⟨0, by decide⟩ ⟨1, by decide⟩) ∨
      ev ∈ e.execution.threadEvents (coord ⟨1, by decide⟩ ⟨0, by decide⟩) ∨
      ev ∈ e.execution.threadEvents (coord ⟨1, by decide⟩ ⟨1, by decide⟩) ↔ _
    rw [hev, hev, hev, hev]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩, h⟩
      · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, h⟩
      · exact ⟨⟨1, by decide⟩, ⟨0, by decide⟩, h⟩
      · exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩, h⟩
    · rintro ⟨b, l, h⟩
      fin_cases b <;> fin_cases l
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  simp only [ConsistencyWitness.graph, ObservedExecution.toGraph, ObservedExecution.events,
    List.mem_append, List.mem_singleton, or_assoc]
  rw [hexec]
  rfl

private theorem fixed_writes_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l))
    (wid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (w.graph (.single e)).toByteGraph.writes wid byte v) :
    ∃ (b : Cta) (l : Lane) (i : Fin 4),
      byte = ⟨(Buffer.outFor b).alloc, 4 * l.val + i.val⟩ ∧
      v = realBytes .f32 (threadOutput (val b l) (partnerSq b l)) i ∧
      (w.graph (.single e)).event? wid =
        some (storeGlobalEvent p b l (Buffer.outFor b) (noWrap (Buffer.outFor b)) 28
          (threadOutput (val b l) (partnerSq b l))) := by
  obtain ⟨op, hm, acc, hwacc, hat⟩ := hw
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hm
  cases he : (w.graph (.single e)).event? wid with
  | none => simp [he] at hm
  | some ev =>
    simp only [he, Option.bind_some] at hm
    have hmem := (graph_events_mem hev ev).mp (List.mem_of_getElem? he)
    rcases hmem with rfl | ⟨b, l, hmem⟩ | rfl | hobs
    · simp [Event.memory?] at hm
    · simp only [fixedThreadEventsGen, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [startEvent, Event.memory?] at hm
      · simp [paramEvent64, Event.memory?] at hm; subst hm; simp at hwacc
      · simp [paramEvent64, Event.memory?] at hm; subst hm; simp at hwacc
      · simp [paramEvent32, Event.memory?] at hm; subst hm; simp at hwacc
      · simp [paramEvent32, Event.memory?] at hm; subst hm; simp at hwacc
      · simp [loadGlobalEvent, Event.memory?] at hm; subst hm; simp at hwacc
      · simp [shflEventScalar, Event.memory?] at hm
      · simp [storeGlobalEvent, Event.memory?] at hm; subst hm
        simp only [Option.some.injEq] at hwacc; subst hwacc
        change (globalAccessF32 p (Buffer.outFor b) l (noWrap (Buffer.outFor b))
          (threadOutput (val b l) (partnerSq b l))).atPhysical (memory p).layout byte v at hat
        rw [global_atPhysical_iff p noWrap disjoint] at hat
        obtain ⟨i, hb, hv⟩ := hat
        exact ⟨b, l, i, hb, hv, rfl⟩
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · obtain ⟨site, _, rfl⟩ := List.mem_map.mp hobs
      simp [observerEvent, Event.memory?] at hm; subst hm; simp at hwacc

private theorem fixed_reads_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l))
    (rid : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : (w.graph (.single e)).toByteGraph.reads rid byte v) :
    byte.allocation = 4 ∨
    byte.allocation = 0 ∨ byte.allocation = 1 ∨
    ∃ site ∈ e.domain.sites,
      (w.graph (.single e)).event? rid = some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      byte = site.physical := by
  obtain ⟨op, hm, acc, hracc, hat⟩ := hr
  simp only [ExecutionGraph.toByteGraph, ExecutionGraph.memory?] at hm
  cases he : (w.graph (.single e)).event? rid with
  | none => simp [he] at hm
  | some ev =>
    simp only [he, Option.bind_some] at hm
    have hmem := (graph_events_mem hev ev).mp (List.mem_of_getElem? he)
    rcases hmem with rfl | ⟨b, l, hmem⟩ | rfl | hobs
    · simp [Event.memory?] at hm
    · simp only [fixedThreadEventsGen, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [startEvent, Event.memory?] at hm
      · simp [paramEvent64, Event.memory?] at hm; subst hm
        simp only [Option.some.injEq] at hracc; subst hracc
        change (paramAccess64 0 _ _).atPhysical (memory p).layout byte v at hat
        rw [param64_atPhysical_iff] at hat; obtain ⟨_, rfl, _⟩ := hat; exact Or.inl rfl
      · simp [paramEvent64, Event.memory?] at hm; subst hm
        simp only [Option.some.injEq] at hracc; subst hracc
        change (paramAccess64 8 _ _).atPhysical (memory p).layout byte v at hat
        rw [param64_atPhysical_iff] at hat; obtain ⟨_, rfl, _⟩ := hat; exact Or.inl rfl
      · simp [paramEvent32, Event.memory?] at hm; subst hm
        simp only [Option.some.injEq] at hracc; subst hracc
        change (paramAccess32 16 _ _).atPhysical (memory p).layout byte v at hat
        rw [param32_atPhysical_iff] at hat; obtain ⟨_, rfl, _⟩ := hat; exact Or.inl rfl
      · simp [paramEvent32, Event.memory?] at hm; subst hm
        simp only [Option.some.injEq] at hracc; subst hracc
        change (paramAccess32 20 _ _).atPhysical (memory p).layout byte v at hat
        rw [param32_atPhysical_iff] at hat; obtain ⟨_, rfl, _⟩ := hat; exact Or.inl rfl
      · simp [loadGlobalEvent, Event.memory?] at hm; subst hm
        simp only [Option.some.injEq] at hracc; subst hracc
        change (globalAccessF32 p (Buffer.inFor b) l _ _).atPhysical (memory p).layout byte v at hat
        rw [global_atPhysical_iff p noWrap disjoint] at hat; obtain ⟨_, rfl, _⟩ := hat
        fin_cases b <;> simp [Buffer.inFor, Buffer.alloc]
      · simp [shflEventScalar, Event.memory?] at hm
      · simp [storeGlobalEvent, Event.memory?] at hm; subst hm; simp at hracc
      · simp [exitEvent, Event.memory?] at hm
    · simp [Event.memory?] at hm
    · obtain ⟨site, hs, rfl⟩ := List.mem_map.mp hobs
      simp [observerEvent, Event.memory?] at hm; subst hm
      simp only [Option.some.injEq] at hracc; subst hracc
      change ({ footprint := singletonFootprint site.address, payload := fun _ => e.observed site.physical } :
        MemoryAccess SymbolicByte).atPhysical (memory p).layout byte v at hat
      rw [access_atPhysical_iff] at hat
      obtain ⟨i, hlay, _⟩ := hat
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; simp [singletonFootprint] at this; omega)
      subst hi
      have hba : (singletonFootprint site.address).byteAt ⟨0, Nat.zero_lt_one⟩ = site.address := by
        simp [singletonFootprint, Footprint.byteAt]
      rw [hba] at hlay
      change (fixedKernel p profile initial).memory.layout site.address = some byte at hlay
      rw [e.domain.resolved site hs] at hlay
      exact Or.inr (Or.inr (Or.inr ⟨site, hs, rfl, (Option.some.inj hlay).symm⟩))

private theorem fixed_write_cause_to_observer {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l))
    (rid wid : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (her : (w.graph (.single e)).event? rid = some (observerEvent geometry.launch site (e.observed site.physical)))
    (vw : SymbolicByte) (hw : (w.graph (.single e)).toByteGraph.writes wid site.physical vw) :
    w.cause (.single e) site.physical wid rid := by
  obtain ⟨b, l, i, hphys, _, hew⟩ := fixed_writes_cases noWrap disjoint hev wid site.physical vw hw
  let g := w.graph (.single e)
  have hexit_mem : exitEvent b l 29 ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨b, l, by simp [fixedThreadEventsGen]⟩))
  obtain ⟨exitId, hexit⟩ := List.mem_iff_getElem?.mp hexit_mem
  change g.event? exitId = some (exitEvent b l 29) at hexit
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
    Or.inl ⟨_, _, ⟨thread b l, 29, 0, 0⟩, geometry.launch, hexit, hend, rfl, rfl, rfl, rfl,
      LaunchGeometry.threadId_launch geometry (coord b l)⟩
  have hobs : g.completionSW endId rid :=
    Or.inr (Or.inl ⟨_, _, geometry.launch, site.address, hend, her, rfl, rfl, rfl, ⟨_, rfl⟩⟩)
  have hm : g.memory? wid = some ⟨.gpuThread (thread b l), .store, ⟨.weak, none, .generic⟩,
      none, some (globalAccessF32 p (Buffer.outFor b) l (noWrap (Buffer.outFor b))
        (threadOutput (val b l) (partnerSq b l)))⟩ := by
    simp [g, ExecutionGraph.memory?, hew, storeGlobalEvent, Event.memory?]
  let waddr := (globalAccessF32 p (Buffer.outFor b) l (noWrap (Buffer.outFor b))
    (threadOutput (val b l) (partnerSq b l))).footprint.byteAt i
  have hb := noWrap (Buffer.outFor b); have hl := l.isLt; have hi := i.isLt
  have hmod : (p.base (Buffer.outFor b) + 4 * l.val) % 2^64 = p.base (Buffer.outFor b) + 4 * l.val :=
    Nat.mod_eq_of_lt (by omega)
  have hlay : (memory p).layout waddr = some site.physical := by
    rw [hphys]
    have hadd : BitVec.ofNat 64 ((BitVec.ofNat 64 (p.base (Buffer.outFor b) + 4 * l.val)).toNat + i.val) =
        BitVec.ofNat 64 (p.base (Buffer.outFor b) + (4 * l.val + i.val)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, hmod, Nat.add_assoc]
    simp only [waddr, globalAccessF32, Footprint.byteAt]; rw [hadd]
    exact memory_global_buffer p noWrap disjoint (Buffer.outFor b) (4 * l.val + i.val) (by omega)
  have hcont : (globalAccessF32 p (Buffer.outFor b) l (noWrap (Buffer.outFor b))
      (threadOutput (val b l) (partnerSq b l))).footprint.contains waddr := by
    have hmod2 : (p.base (Buffer.outFor b) + 4 * l.val + i.val) % 2^64 =
        p.base (Buffer.outFor b) + 4 * l.val + i.val := Nat.mod_eq_of_lt (by omega)
    simp only [waddr, globalAccessF32, Footprint.byteAt, Footprint.contains, BitVec.toNat_ofNat, hmod, hmod2]
    exact ⟨trivial, by omega, by omega⟩
  have hwaddr : g.accessesAddress wid waddr site.physical :=
    ⟨hlay, _, _, hm, Or.inr rfl, hcont⟩
  have hpo : g.po wid exitId := by
    refine ⟨⟨thread b l, 28, 0, 0⟩, ⟨thread b l, 29, 0, 0⟩, ?_, ?_, rfl, Or.inl (show 28 < 29 by decide)⟩
    · simp [g, ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint, hexit, exitEvent, Event.programPoint, EventOrigin.programPoint]
  have hord := g.completion_cause_from_exit w.barriers site.physical wid exitId endId rid
    waddr site.address .generic .generic hwaddr hraddr ⟨_, hm, rfl⟩ ⟨_, hr, rfl⟩
    (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause w.barriers w.mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause w.barriers w.mbarriers site.physical hord)

private theorem fixed_no_dataRace {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hc : CandidateConstraints (.single e) w)
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l))
    (a b' : Nat) (hr : (w.graph (.single e)).toByteGraph.dataRace (w.graph (.single e)).po (w.cause (.single e)) a b') :
    False := by
  obtain ⟨byte, ⟨hneq, _, hconf⟩, hnotc, hnotc', _⟩ := hr
  rcases hconf with ⟨⟨_, hw⟩, ⟨_, hr'⟩ | ⟨_, hw2⟩⟩ | ⟨⟨_, hr'⟩, ⟨_, hw⟩⟩
  · obtain ⟨b1, _, _, hb1, _, _⟩ := fixed_writes_cases noWrap disjoint hev a byte _ hw
    rcases fixed_reads_cases noWrap disjoint hev b' byte _ hr' with h4 | h0 | h1 | ⟨site, hs, her, hsite⟩
    · fin_cases b1 <;> simp [hb1, Buffer.outFor, Buffer.alloc] at h4
    · fin_cases b1 <;> simp [hb1, Buffer.outFor, Buffer.alloc] at h0
    · fin_cases b1 <;> simp [hb1, Buffer.outFor, Buffer.alloc] at h1
    · subst hsite
      exact hnotc (fixed_write_cause_to_observer noWrap disjoint hev b' a site hs her _ hw)
  · obtain ⟨b1, l1, i1, hb1, _, he1⟩ := fixed_writes_cases noWrap disjoint hev a byte _ hw
    obtain ⟨b2, l2, i2, hb2, _, he2⟩ := fixed_writes_cases noWrap disjoint hev b' byte _ hw2
    have hbb := hb1.symm.trans hb2
    have halloc : (Buffer.outFor b1).alloc = (Buffer.outFor b2).alloc := congrArg PhysicalByte.allocation hbb
    have hb_eq : b1 = b2 := by
      fin_cases b1 <;> fin_cases b2 <;> simp [Buffer.outFor, Buffer.alloc] at halloc ⊢
    subst hb_eq
    have hoff : 4 * l1.val + i1.val = 4 * l2.val + i2.val := congrArg PhysicalByte.offset hbb
    have hl_eq : l1 = l2 := Fin.ext (by have := i1.isLt; have := i2.isLt; omega)
    subst hl_eq
    exact hneq (hc.programPoints a b' ⟨thread b1 l1, 28, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, he1, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [ExecutionGraph.programPoint, he2, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint]))
  · obtain ⟨b1, _, _, hb1, _, _⟩ := fixed_writes_cases noWrap disjoint hev b' byte _ hw
    rcases fixed_reads_cases noWrap disjoint hev a byte _ hr' with h4 | h0 | h1 | ⟨site, hs, her, hsite⟩
    · fin_cases b1 <;> simp [hb1, Buffer.outFor, Buffer.alloc] at h4
    · fin_cases b1 <;> simp [hb1, Buffer.outFor, Buffer.alloc] at h0
    · fin_cases b1 <;> simp [hb1, Buffer.outFor, Buffer.alloc] at h1
    · subst hsite
      exact hnotc' (fixed_write_cause_to_observer noWrap disjoint hev a b' site hs her _ hw)

private theorem fixed_noMixedSizeRace {p : Params} {profile : MachineProfile}
    {initial : InitialMemory}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (noWrap : ∀ buf, p.base buf + 8 ≤ 2^64)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (hc : CandidateConstraints (.single e) w)
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l)) :
    (w.graph (.single e)).toByteGraph.noMixedSizeRace (w.graph (.single e)).po (w.cause (.single e)) := by
  intro a b hr _
  exact False.elim (fixed_no_dataRace noWrap disjoint hc hev a b hr)

private theorem fixed_input_eq {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {x : Cta → Lane → ℝ} (hpre : Pre p initial x)
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p hpre.noWrap b l (val b l) (outScalar b l) (partnerSq b l)) :
    ∀ b l, val b l = x b l := by
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.noWrap hpre.disjoint hc hev)
  intro b l
  apply represented_real_unique .f32 (realBytes .f32 (val b l)) (val b l) (x b l)
    (realBytes_represents .f32 (val b l))
  intro i
  have hmem : loadGlobalEvent p b l (Buffer.inFor b) (hpre.noWrap (Buffer.inFor b)) 15 (val b l) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨b, l, by simp [fixedThreadEventsGen]⟩))
  obtain ⟨rid, her⟩ := List.mem_iff_getElem?.mp hmem
  change g.event? rid = some (loadGlobalEvent p b l (Buffer.inFor b) (hpre.noWrap (Buffer.inFor b)) 15 (val b l)) at her
  let byte : PhysicalByte := ⟨(Buffer.inFor b).alloc, 4 * l.val + i.val⟩
  have hread : g.toByteGraph.reads rid byte (realBytes .f32 (val b l) i) := by
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, her, loadGlobalEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalAccessF32 p (Buffer.inFor b) l (hpre.noWrap (Buffer.inFor b)) (val b l)).atPhysical
      (memory p).layout byte _
    rw [global_atPhysical_iff p hpre.noWrap hpre.disjoint]
    exact ⟨i, rfl, rfl⟩
  have hunwritten : ∀ wid vw, ¬ g.toByteGraph.writes wid byte vw := by
    intro wid vw hw
    obtain ⟨b', _, _, hb, _, _⟩ := fixed_writes_cases hpre.noWrap hpre.disjoint hev wid byte vw hw
    fin_cases b <;> fin_cases b' <;> simp [byte, Buffer.inFor, Buffer.outFor, Buffer.alloc] at hb
  have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
    rintro (⟨w', vw', hw', _, _⟩ | ⟨w', _, vw', _, hw', _, _, _⟩)
    · exact hunwritten w' vw' hw'
    · exact hunwritten w' vw' hw'
  have hbi : (Buffer.inFor b).alloc = b.val := by fin_cases b <;> rfl
  have hv := ByteGraph.observer_value_of_no_write g.toByteGraph g.po (w.cause (.single e))
    laws.sources laws.values rid byte (realBytes .f32 (val b l) i) hread huntainted hunwritten
  exact hv.trans (by
    change initial byte = _
    simpa [byte, hbi] using hpre.inputBytes b l i)

private theorem fixed_shuffle_cases {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {noWrap : ∀ buf, p.base buf + 8 ≤ 2^64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l))
    (id : Nat) (pt : ProgramPoint) (rec : ShuffleRecord)
    (h : (w.graph (.single e)).shuffle? id = some (pt, rec)) :
    ∃ (b : Cta) (l : Lane),
      pt = ⟨thread b l, 21, 0, 0⟩ ∧
      rec = ⟨.butterfly, ⟨1, 31, 3⟩, .real .f32 (val b l * val b l), outScalar b l⟩ ∧
      (w.graph (.single e)).event? id = some (shflEventScalar b l 21 (val b l * val b l) (outScalar b l)) := by
  simp only [ExecutionGraph.shuffle?] at h
  cases he : (w.graph (.single e)).event? id with
  | none => simp [he] at h
  | some ev =>
    simp only [he, Option.bind_some] at h
    have hmem := (graph_events_mem hev ev).mp (List.mem_of_getElem? he)
    rcases hmem with rfl | ⟨b, l, hmem⟩ | rfl | hobs
    · simp [Event.shuffle?] at h
    · simp only [fixedThreadEventsGen, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [startEvent, Event.shuffle?] at h
      · simp [paramEvent64, Event.shuffle?] at h
      · simp [paramEvent64, Event.shuffle?] at h
      · simp [paramEvent32, Event.shuffle?] at h
      · simp [paramEvent32, Event.shuffle?] at h
      · simp [loadGlobalEvent, Event.shuffle?] at h
      · simp only [shflEventScalar, Event.shuffle?, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨b, l, h.1.symm, h.2.symm, rfl⟩
      · simp [storeGlobalEvent, Event.shuffle?] at h
      · simp [exitEvent, Event.shuffle?] at h
    · simp [Event.shuffle?] at h
    · obtain ⟨site, _, rfl⟩ := List.mem_map.mp hobs
      simp [observerEvent, Event.shuffle?] at h

private theorem fixed_shuffle_partner_eq {p : Params} {profile : MachineProfile}
    {initial : InitialMemory} {noWrap : ∀ buf, p.base buf + 8 ≤ 2^64}
    {e : ObservedExecution (fixedKernel p profile initial)} {w : ConsistencyWitness}
    (hc : CandidateConstraints (.single e) w)
    {val partnerSq : Cta → Lane → ℝ} {outScalar : Cta → Lane → Scalar}
    (hreal : ∀ b l, MachineState.real .f32 (outScalar b l) = .ok (partnerSq b l))
    (hev : ∀ b l, e.execution.threadEvents (coord b l) =
      fixedThreadEventsGen p noWrap b l (val b l) (outScalar b l) (partnerSq b l)) :
    ∀ b l, partnerSq b l = val b (otherLane l) * val b (otherLane l) := by
  let g := w.graph (.single e)
  have hmemSh : ∀ b l, ∃ id, g.event? id = some (shflEventScalar b l 21 (val b l * val b l) (outScalar b l)) :=
    fun b l => List.mem_iff_getElem?.mp
      ((graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨b, l, by simp [fixedThreadEventsGen]⟩)))
  choose shId hsh using hmemSh
  have hshInfo : ∀ b l, g.shuffle? (shId b l) =
      some (⟨thread b l, 21, 0, 0⟩, ⟨.butterfly, ⟨1, 31, 3⟩, .real .f32 (val b l * val b l), outScalar b l⟩) := by
    intro b l; simp [g, ExecutionGraph.shuffle?, hsh b l, shflEventScalar, Event.shuffle?]
  have hgenEq : ∀ b l, w.shuffles.generation (shId b l) = w.shuffles.generation (shId b (otherLane l)) := by
    have hle_eq : ∀ b (l1 l2 : Lane),
        w.shuffles.generation (shId b l1) ≤ w.shuffles.generation (shId b l2) →
        w.shuffles.generation (shId b l2) = w.shuffles.generation (shId b l1) := by
      intro b l1 l2 hle
      rcases hc.shuffles.ready (shId b l1) _ _ (hshInfo b l1) (thread b l2)
          (thread_mem_geometry b l2) (thread_sameWarp b l2 l1) (shfl_control_includes_cta b l2) with
        ⟨other, pt', rec', hoth, hth', hgeq⟩ | ⟨_, hall⟩
      · rcases fixed_shuffle_cases hev other pt' rec' hoth with ⟨b', l', rfl, rfl, hoth_ev⟩
        obtain ⟨rfl, rfl⟩ := thread_injective hth'
        have heq : other = shId b' l' := hc.programPoints other (shId b' l') ⟨thread b' l', 21, 0, 0⟩
          (by simp [ExecutionGraph.programPoint, hoth_ev, shflEventScalar, Event.programPoint, EventOrigin.programPoint])
          (by simp [g, ExecutionGraph.programPoint, hsh b' l', shflEventScalar, Event.programPoint, EventOrigin.programPoint])
        exact (congrArg w.shuffles.generation heq.symm).trans hgeq
      · have hlt := hall (shId b l2) _ _ (hshInfo b l2) rfl
        omega
    intro b l
    rcases Nat.le_total (w.shuffles.generation (shId b l)) (w.shuffles.generation (shId b (otherLane l))) with h | h
    · exact (hle_eq b l (otherLane l) h).symm
    · exact hle_eq b (otherLane l) l h
  intro b l
  have hout : outScalar b l = .real .f32 (val b (otherLane l) * val b (otherLane l)) :=
    hc.shuffles.value (shId b l) (shId b (otherLane l)) _ _ _ _
      (hshInfo b l) (hshInfo b (otherLane l))
      (thread_sameWarp b l (otherLane l)) (hgenEq b l)
      (shfl_bfly_partner b l).symm (shfl_control_includes_cta b (otherLane l))
  have hr := hreal b l
  rw [hout] at hr
  simp [MachineState.real] at hr
  exact hr.symm

/-- Universal functional correctness of `fixedKernel` (`BUG-0024` after PR #3926):
for every valid parameter tuple `(rowsPerBlock, N)` whose 64-bit CTA offset does not wrap,
arbitrary total initial memory, and arbitrary real inputs `x`, every `Consistent`, `Complete`
execution computes the exact warp-reduced RMSNorm output for both CTAs and both lanes. -/
theorem fixed_universal_correctness (p : Params) (initial : InitialMemory) (x : Cta → Lane → ℝ)
    (hpre : Pre p initial x) (profile : MachineProfile)
    (e : ObservedExecution (fixedKernel p profile initial))
    (hcons : Consistent e) (hcomp : e.execution.Complete) :
    Post x e.observe := by
  obtain ⟨w, hc⟩ := Consistent.context_witness hcons
  obtain ⟨val, partnerSq, outScalar, hreal, hev⟩ :=
    fixed_complete_events p profile initial x hpre e.execution hcomp
  have hval := fixed_input_eq hpre hc hev
  have hpart := fixed_shuffle_partner_eq hc hreal hev
  let g := w.graph (.single e)
  have laws := hc.enabled_memory_laws (fixed_noMixedSizeRace hpre.noWrap hpre.disjoint hc hev)
  intro b l i
  have houtVal : threadOutput (val b l) (partnerSq b l) =
      rmsNormVal (x b ⟨0, by decide⟩) (x b ⟨1, by decide⟩) (x b l) := by
    rw [hpart b l, hval b l, hval b (otherLane l)]
    exact threadOutput_eq_rmsNorm x b l
  let byte : PhysicalByte := ⟨(Buffer.outFor b).alloc, 4 * l.val + i.val⟩
  let addr : ByteAddress := ⟨.global 0, BitVec.ofNat 64 (p.base (Buffer.outFor b) + (4 * l.val + i.val))⟩
  have hlay : (memory p).layout addr = some byte :=
    memory_global_buffer p hpre.noWrap hpre.disjoint (Buffer.outFor b) (4 * l.val + i.val)
      (by have := l.isLt; have := i.isLt; omega)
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
  have hmem_w : storeGlobalEvent p b l (Buffer.outFor b) (hpre.noWrap (Buffer.outFor b)) 28
      (threadOutput (val b l) (partnerSq b l)) ∈ g.events :=
    (graph_events_mem hev _).mpr (Or.inr (Or.inl ⟨b, l, by simp [fixedThreadEventsGen]⟩))
  obtain ⟨wid, hew⟩ := List.mem_iff_getElem?.mp hmem_w
  change g.event? wid = some (storeGlobalEvent p b l (Buffer.outFor b) (hpre.noWrap (Buffer.outFor b)) 28
    (threadOutput (val b l) (partnerSq b l))) at hew
  have hwrite : g.toByteGraph.writes wid byte (realBytes .f32 (threadOutput (val b l) (partnerSq b l)) i) := by
    refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hew, storeGlobalEvent, Event.memory?]; rfl,
      _, rfl, ?_⟩
    change (globalAccessF32 p (Buffer.outFor b) l (hpre.noWrap (Buffer.outFor b))
      (threadOutput (val b l) (partnerSq b l))).atPhysical (memory p).layout byte _
    rw [global_atPhysical_iff p hpre.noWrap hpre.disjoint]
    exact ⟨i, rfl, rfl⟩
  have hunique : ∀ other written, g.toByteGraph.writes other byte written →
      other = wid ∧ written = realBytes .f32 (threadOutput (val b l) (partnerSq b l)) i := by
    intro other written hwo
    obtain ⟨b', l', i', hb, hv, heo⟩ := fixed_writes_cases hpre.noWrap hpre.disjoint hev other byte written hwo
    have halloc : (Buffer.outFor b').alloc = (Buffer.outFor b).alloc :=
      (congrArg PhysicalByte.allocation hb).symm
    have hb_eq : b' = b := by
      fin_cases b <;> fin_cases b' <;> simp [Buffer.outFor, Buffer.alloc] at halloc ⊢
    subst b'
    have hoff : 4 * l'.val + i'.val = 4 * l.val + i.val := (congrArg PhysicalByte.offset hb).symm
    have hl_eq : l' = l := Fin.ext (by have := i.isLt; have := i'.isLt; omega)
    subst l'
    have hi_eq : i' = i := Fin.ext (by omega)
    subst i'
    exact ⟨hc.programPoints other wid ⟨thread b l, 28, 0, 0⟩
      (by simp [ExecutionGraph.programPoint, heo, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint])
      (by simp [g, ExecutionGraph.programPoint, hew, storeGlobalEvent, Event.programPoint, EventOrigin.programPoint]), hv⟩
  have huntainted : ¬ g.toByteGraph.tainted g.po (w.cause (.single e)) rid byte := by
    rintro (⟨w', _, _, hrace, _⟩ | ⟨w1, w2, _, _, _, _, hrace, _⟩)
    · exact fixed_no_dataRace hpre.noWrap hpre.disjoint hc hev rid w' hrace
    · exact fixed_no_dataRace hpre.noWrap hpre.disjoint hc hev w1 w2 hrace
  have hvis : w.cause (.single e) byte wid rid := by
    have hws : g.toByteGraph.writes wid site.physical
        (realBytes .f32 (threadOutput (val b l) (partnerSq b l)) i) := by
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
    (realBytes .f32 (threadOutput (val b l) (partnerSq b l)) i)
    hread huntainted hwrite (fun written h => (hunique wid written h).2) hvis hlatest
  have hobsEq := (e.observe_allocated geometry.launch.device addr.offset byte hlay).trans hv
  have hbo : (Buffer.outFor b).alloc = 2 + b.val := by fin_cases b <;> rfl
  rw [houtVal] at hobsEq
  simpa [byte, hbo] using hobsEq

#print axioms fixed_universal_correctness

end Cutlass.Bug0024RmsNormOffset
