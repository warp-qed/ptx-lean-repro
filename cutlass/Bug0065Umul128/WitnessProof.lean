import cutlass.Bug0065Umul128.CorrectnessProof

namespace Cutlass.Bug0065Umul128
open PTX.Model
set_option maxHeartbeats 400000

def witnessOracle (a b : Word64) : Oracle :=
  fun q => if q = 0 then .scalar (.bits 64 a) else .scalar (.bits 64 b)

def resultMemory (initial : InitialMemory) (outLo outHi : Word64) : InitialMemory :=
  fun byte =>
    if h2 : byte.allocation = 2 ∧ byte.offset < 8 then
      integerBytes 8 outLo ⟨byte.offset, h2.2⟩
    else if h3 : byte.allocation = 3 ∧ byte.offset < 8 then
      integerBytes 8 outHi ⟨byte.offset, h3.2⟩
    else initial byte

def selectedSource (byte : PhysicalByte) : WriteSource :=
  if byte.allocation = 2 then .event 8
  else if byte.allocation = 3 then .event 9
  else .initial

def witnessEvents (p : Params) (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (a b outLo outHi : Word64) (sLo sHi sEx : Nat) : List (Event SymbolicByte) :=
  [ startEvent
  , paramEvent p ⟨0, by decide⟩
  , paramEvent p ⟨1, by decide⟩
  , paramEvent p ⟨2, by decide⟩
  , paramEvent p ⟨3, by decide⟩
  , loadGlobalEvent p .inA (noWrap .inA) 9 a
  , loadGlobalEvent p .inB (noWrap .inB) 10 b
  , storeGlobalEvent p .outLo (noWrap .outLo) sLo outLo
  , storeGlobalEvent p .outHi (noWrap .outHi) sHi outHi
  , exitEvent sEx ]

def witnessPrefix (p : Params) (noWrap : ∀ b, p.base b + 8 ≤ 2^64)
    (a b outLo outHi : Word64) (sLo sHi sEx : Nat) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch, .boundary .kernelStart⟩] ++
  witnessEvents p noWrap a b outLo outHi sLo sHi sEx ++
  [⟨.boundary geometry.launch, .boundary .kernelEnd⟩]

private structure WitnessSetup where
  prog : List Instruction
  p : Params
  profile : MachineProfile
  initial : InitialMemory
  a : Word64
  b : Word64
  outLo : Word64
  outHi : Word64
  sLo : Nat
  sHi : Nat
  sEx : Nat
  pre : Pre p initial a b
  hord : 10 < sLo ∧ sLo < sHi ∧ sHi < sEx
  exec : ExecutionCandidate ⟨prog, geometry, profile, memory p, initial⟩
  hcomp : exec.Complete
  hev : exec.events = witnessEvents p pre.noWrap a b outLo outHi sLo sHi sEx

private def WitnessSetup.kernel (S : WitnessSetup) : KernelLaunch :=
  ⟨S.prog, geometry, S.profile, memory S.p, S.initial⟩

private def WitnessSetup.obs (S : WitnessSetup) : ObservedExecution S.kernel :=
  ⟨S.exec, observationDomain S.p S.pre.noWrap S.pre.disjoint, resultMemory S.initial S.outLo S.outHi⟩

private def WitnessSetup.pfx (S : WitnessSetup) : List (Event SymbolicByte) :=
  witnessPrefix S.p S.pre.noWrap S.a S.b S.outLo S.outHi S.sLo S.sHi S.sEx

private noncomputable def WitnessSetup.witness (S : WitnessSetup) : ConsistencyWitness :=
  let base := S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
  { rf := fun byte source read => source = selectedSource byte ∧ base.toByteGraph.readsByte read byte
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
        observerEvent geometry.launch site (resultMemory S.initial S.outLo S.outHi site.physical)) := by
  simp only [WitnessSetup.obs, WitnessSetup.pfx, WitnessSetup.kernel, ObservedExecution.events,
    ObservedExecution.observerEvents, observationDomain, witnessPrefix, S.hev, List.append_assoc]

private theorem WitnessSetup.pfx_len (S : WitnessSetup) : S.pfx.length = 12 := by
  simp [WitnessSetup.pfx, witnessPrefix, witnessEvents]

private theorem WitnessSetup.event_partition (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    (id < 12 ∧ S.pfx[id]? = some ev) ∨
    (12 ≤ id ∧ ∃ site ∈ observationSites S.p,
      ev = observerEvent geometry.launch site (resultMemory S.initial S.outLo S.outHi site.physical)) := by
  have he' : S.obs.events[id]? = some ev := he
  by_cases hi : id < 12
  · left
    refine ⟨hi, ?_⟩
    rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; exact hi)] at he'
    exact he'
  · right
    refine ⟨by omega, ?_⟩
    rw [S.obs_events, List.getElem?_append_right (by rw [S.pfx_len]; omega)] at he'
    obtain ⟨site, hs, heq⟩ := List.mem_map.mp (List.mem_of_getElem? he')
    exact ⟨site, hs, heq.symm⟩

private theorem WitnessSetup.prefix_event (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (hi : id < 12) :
    (S.obs.toGraph rf co sc).event? id = S.pfx[id]? := by
  change S.obs.events[id]? = _
  rw [S.obs_events]
  exact List.getElem?_append_left (by rw [S.pfx_len]; exact hi)

private theorem WitnessSetup.plain (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).PlainEvents := by
  intro id ev he
  rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨_, site, _, rfl⟩
  · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
        id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
      cases hp
      simp [PlainEvent, startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent]
  · simp [PlainEvent, observerEvent]

private theorem WitnessSetup.no_release (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    ev.hasRelease = false := by
  rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨_, site, _, rfl⟩
  · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
        id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
      cases hp
      simp [Event.hasRelease, startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent]
  · simp [Event.hasRelease, observerEvent]

private theorem WitnessSetup.ownership (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).eventOwnership := by
  intro id ev he
  rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨_, site, _, rfl⟩
  · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
        id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
      cases hp
      simp [Event.ownershipOK, Event.memory?, EventOrigin.participant,
        startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

private def instAt (sLo sHi sEx : Nat) : Nat → Nat
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 9
  | 7 => 10
  | 8 => sLo
  | 9 => sHi
  | 10 => sEx
  | _ => 0

private theorem WitnessSetup.programPoint_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (pt : ProgramPoint)
    (h : (S.obs.toGraph rf co sc).programPoint id = some pt) :
    1 ≤ id ∧ id ≤ 10 ∧ pt = ⟨thread0, instAt S.sLo S.sHi S.sEx id, 0, 0⟩ := by
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.programPoint, he] at h
  | some ev =>
    have hp' : ev.programPoint = some pt := by simpa [ExecutionGraph.programPoint, he] using h
    rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨_, site, _, rfl⟩
    · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
          id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
        cases hp
        simp [startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent,
          Event.programPoint, EventOrigin.programPoint] at hp'
        try (subst hp'; exact ⟨by omega, by omega, rfl⟩)
    · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hp'

private theorem WitnessSetup.programPoints_unique (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).uniqueProgramPoints := by
  intro i j pt hi hj
  obtain ⟨hi1, hi2, rfl⟩ := S.programPoint_cases rf co sc i pt hi
  obtain ⟨hj1, hj2, heq⟩ := S.programPoint_cases rf co sc j _ hj
  have hinst : instAt S.sLo S.sHi S.sEx i = instAt S.sLo S.sHi S.sEx j := by
    injection heq
  rcases S.hord with ⟨h1, h2, h3⟩
  have ci : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  have cj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases ci with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases cj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instAt] at hinst <;> omega

private theorem WitnessSetup.po_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : (S.obs.toGraph rf co sc).po x y) : x < y := by
  obtain ⟨px, py, hpx, hpy, _, hlt⟩ := h
  obtain ⟨hx1, hx2, rfl⟩ := S.programPoint_cases rf co sc x px hpx
  obtain ⟨hy1, hy2, rfl⟩ := S.programPoint_cases rf co sc y py hpy
  have hlti : instAt S.sLo S.sHi S.sEx x < instAt S.sLo S.sHi S.sEx y := by
    rcases hlt with h1 | ⟨_, h2⟩
    · exact h1
    · dsimp only at h2; omega
  rcases S.hord with ⟨h1, h2, h3⟩
  have cx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by omega
  have cy : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 := by omega
  rcases cx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases cy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [instAt] at hlti <;> omega

private theorem WitnessSetup.completion_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : (S.obs.toGraph rf co sc).completionSW x y) : x < y := by
  have hev_id : ∀ id ev,
      (S.obs.toGraph rf co sc).event? id = some ev →
      (ev.kind = .threadExit → id = 10) ∧
      (ev.kind = .boundary .kernelEnd → id = 11) ∧
      (ev.kind = .boundary .kernelStart → id = 0) ∧
      (ev.kind = .threadStart → id = 1) ∧
      (∀ l a', ev.origin = .observer l a' → 12 ≤ id) := by
    intro id ev he
    rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨hi, site, _, rfl⟩
    · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
          id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
        cases hp
        simp [startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent]
    · simp [observerEvent, hi]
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

private theorem WitnessSetup.write_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.obs.toGraph rf co sc).toByteGraph.writes id byte v) :
    (id = 8 ∧ ∃ i : Fin 8, byte = ⟨2, i.val⟩ ∧ v = integerBytes 8 S.outLo i) ∨
    (id = 9 ∧ ∃ i : Fin 8, byte = ⟨3, i.val⟩ ∧ v = integerBytes 8 S.outHi i) := by
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨_, site, _, rfl⟩
    · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
          id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
        cases hp
        simp [startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent, Event.memory?] at hm
        try (subst hm; cases hwr)
      · change (globalAccess S.p .outLo (S.pre.noWrap .outLo) S.outLo).atPhysical (memory S.p).layout byte v at hph
        rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .outLo] at hph
        exact Or.inl ⟨rfl, hph⟩
      · change (globalAccess S.p .outHi (S.pre.noWrap .outHi) S.outHi).atPhysical (memory S.p).layout byte v at hph
        rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .outHi] at hph
        exact Or.inr ⟨rfl, hph⟩
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem WitnessSetup.write_lo (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (i : Fin 8) :
    (S.obs.toGraph rf co sc).toByteGraph.writes 8 ⟨2, i.val⟩ (integerBytes 8 S.outLo i) := by
  have he8 := S.prefix_event rf co sc 8 (by decide)
  simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at he8
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he8, storeGlobalEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (globalAccess S.p .outLo (S.pre.noWrap .outLo) S.outLo).atPhysical (memory S.p).layout ⟨2, i.val⟩ _
  rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .outLo]
  exact ⟨i, rfl, rfl⟩

private theorem WitnessSetup.write_hi (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (i : Fin 8) :
    (S.obs.toGraph rf co sc).toByteGraph.writes 9 ⟨3, i.val⟩ (integerBytes 8 S.outHi i) := by
  have he9 := S.prefix_event rf co sc 9 (by decide)
  simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ] at he9
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he9, storeGlobalEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (globalAccess S.p .outHi (S.pre.noWrap .outHi) S.outHi).atPhysical (memory S.p).layout ⟨3, i.val⟩ _
  rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .outHi]
  exact ⟨i, rfl, rfl⟩

private theorem WitnessSetup.writes_unique (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (S.obs.toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : (S.obs.toGraph rf co sc).toByteGraph.writes y byte vy) :
    x = y ∧ vx = vy := by
  rcases S.write_cases rf co sc x byte vx hx with ⟨rfl, i, rfl, rfl⟩ | ⟨rfl, i, rfl, rfl⟩ <;>
  rcases S.write_cases rf co sc y _ vy hy with ⟨rfl, j, hb, rfl⟩ | ⟨rfl, j, hb, rfl⟩
  · have : i = j := Fin.ext (by simpa using congrArg PhysicalByte.offset hb)
    subst this; exact ⟨rfl, rfl⟩
  · simp at hb
  · simp at hb
  · have : i = j := Fin.ext (by simpa using congrArg PhysicalByte.offset hb)
    subst this; exact ⟨rfl, rfl⟩

private theorem WitnessSetup.selected_of_write (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.obs.toGraph rf co sc).toByteGraph.writes id byte v) :
    selectedSource byte = .event id := by
  rcases S.write_cases rf co sc id byte v hw with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> simp [selectedSource]

private theorem WitnessSetup.read_values (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : (S.obs.toGraph rf co sc).toByteGraph.reads id byte v) :
    (selectedSource byte = .initial ∧ S.initial byte = v) ∨
    (∃ w, selectedSource byte = .event w ∧ w < id ∧
      (S.obs.toGraph rf co sc).toByteGraph.writes w byte v) := by
  obtain ⟨op, hop, acc, hrd, hph⟩ := hr
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.event_partition rf co sc id ev he with ⟨hi, hp⟩ | ⟨hi, site, hs, rfl⟩
    · have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 ∨ id = 6 ∨ id = 7 ∨
          id = 8 ∨ id = 9 ∨ id = 10 ∨ id = 11 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [WitnessSetup.pfx, witnessPrefix, witnessEvents, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ] at hp
        cases hp
        simp [startEvent, paramEvent, loadGlobalEvent, storeGlobalEvent, exitEvent, Event.memory?] at hm
        try (subst hm; cases hrd)
      · change (paramAccess ⟨0, by decide⟩ (parameterPointer S.p 0)).atPhysical (memory S.p).layout byte v at hph
        rw [param_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [selectedSource], S.pre.parameterBytes ⟨0, by decide⟩ i⟩
      · change (paramAccess ⟨1, by decide⟩ (parameterPointer S.p 1)).atPhysical (memory S.p).layout byte v at hph
        rw [param_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [selectedSource], S.pre.parameterBytes ⟨1, by decide⟩ i⟩
      · change (paramAccess ⟨2, by decide⟩ (parameterPointer S.p 2)).atPhysical (memory S.p).layout byte v at hph
        rw [param_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [selectedSource], S.pre.parameterBytes ⟨2, by decide⟩ i⟩
      · change (paramAccess ⟨3, by decide⟩ (parameterPointer S.p 3)).atPhysical (memory S.p).layout byte v at hph
        rw [param_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [selectedSource], S.pre.parameterBytes ⟨3, by decide⟩ i⟩
      · change (globalAccess S.p .inA (S.pre.noWrap .inA) S.a).atPhysical (memory S.p).layout byte v at hph
        rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .inA] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputA i⟩
      · change (globalAccess S.p .inB (S.pre.noWrap .inB) S.b).atPhysical (memory S.p).layout byte v at hph
        rw [global_atPhysical_iff S.p S.pre.noWrap S.pre.disjoint .inB] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [selectedSource, Buffer.alloc], S.pre.inputB i⟩
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hrd
      have hres := (observationDomain S.p S.pre.noWrap S.pre.disjoint).resolved site hs
      obtain ⟨rfl, rfl⟩ := observer_access_physical_unique (memory S.p).layout site
        (resultMemory S.initial S.outLo S.outHi site.physical) byte v hres hph
      have hsite_shape : site.physical.allocation < 4 ∧ site.physical.offset < 8 := by
        simp only [observationSites, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hs
        rcases hs with ⟨fb, fo, rfl⟩
        exact ⟨fb.isLt, fo.isLt⟩
      rcases site with ⟨addr, ⟨alloc, off⟩⟩
      dsimp only at hsite_shape ⊢
      by_cases h2 : alloc = 2
      · subst h2
        refine Or.inr ⟨8, by simp [selectedSource], by omega, ?_⟩
        simpa [resultMemory, hsite_shape.2] using S.write_lo rf co sc ⟨off, hsite_shape.2⟩
      · by_cases h3 : alloc = 3
        · subst h3
          refine Or.inr ⟨9, by simp [selectedSource], by omega, ?_⟩
          simpa [resultMemory, hsite_shape.2] using S.write_hi rf co sc ⟨off, hsite_shape.2⟩
        · left
          refine ⟨by simp [selectedSource, h2, h3], ?_⟩
          simp [resultMemory, h2, h3]

private theorem WitnessSetup.candidate_constraints (S : WitnessSetup) :
    CandidateConstraints (.single S.obs) S.witness := by
  let g := S.witness.graph (.single S.obs)
  have plain := S.plain S.witness.rf S.witness.co S.witness.sc
  have hrf_fwd : ∀ byte wr rd, g.rf byte (.event wr) rd → wr < rd := by
    intro byte wr rd h
    obtain ⟨v, hr⟩ := h.2
    rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with
      ⟨hs, _⟩ | ⟨wr', hs, hlt, _⟩
    · have := h.1.trans hs; cases this
    · have := WriteSource.event.inj (h.1.trans hs); subst wr'; exact hlt
  have hfr_empty : ∀ byte rd wr, ¬ g.toByteGraph.fr byte rd wr := by
    rintro byte rd wr ⟨src, hrf, rfl, _, v, heq, hw⟩
    cases heq
    have hs := S.selected_of_write S.witness.rf S.witness.co S.witness.sc wr byte v hw
    have : WriteSource.initial = .event wr := hrf.1.trans hs
    cases this
  have hcause_fwd : ∀ byte x y, S.witness.cause (.single S.obs) byte x y → x < y :=
    ExecutionGraph.PlainEvents.cause_forward g plain
      (S.no_release S.witness.rf S.witness.co S.witness.sc)
      (fun _ _ h => h)
      (S.po_forward S.witness.rf S.witness.co S.witness.sc)
      (S.completion_forward S.witness.rf S.witness.co S.witness.sc)
      hrf_fwd S.witness.barriers S.witness.mbarriers
  have hsel_ex : ∀ rd byte, g.toByteGraph.readsByte rd byte → g.toByteGraph.sourceExists byte (selectedSource byte) := by
    intro rd byte ⟨v, hr⟩
    rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with
      ⟨hs, _⟩ | ⟨wr, hs, _, hw⟩
    · rw [hs]; exact ⟨S.initial byte, rfl⟩
    · rw [hs]; exact ⟨v, hw⟩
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro rd byte hr _
      exact ⟨selectedSource byte, hsel_ex rd byte hr, ⟨rfl, hr⟩, fun _ hs => hs.1⟩
    · intro rd byte src v hr _ hrf
      rw [hrf.1]
      rcases S.read_values S.witness.rf S.witness.co S.witness.sc rd byte v hr with
        ⟨he, hv⟩ | ⟨wr, he, _, hw⟩
      · rw [he]; exact hv
      · rw [he]; exact hw
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rintro byte src ⟨rfl, _, _, h, _⟩; cases h
      · rintro byte x y z ⟨rfl, _, _, rfl, _⟩ ⟨h, _⟩; cases h
      · rintro byte src tgt ⟨rfl, wr, v, rfl, hw⟩; exact ⟨⟨S.initial byte, rfl⟩, ⟨v, hw⟩⟩
      · intro byte wr v hw; exact ⟨rfl, wr, v, rfl, hw⟩
    · intro byte x y vx vy hne hx hy _
      exact False.elim (hne (S.writes_unique S.witness.rf S.witness.co S.witness.sc x y byte vx vy hx hy).1)
    · intro byte x y _; constructor <;> intro h <;> cases h.1
    · intro x y byte vx vy hx hy hc
      have heq := (S.writes_unique S.witness.rf S.witness.co S.witness.sc x y byte vx vy hx hy).1
      have hlt := hcause_fwd byte x y hc
      omega
    · rintro rd wr byte other src _ _ ⟨v, hw⟩ _ ⟨rfl, _, _, _, _⟩ hrf
      have hs := S.selected_of_write S.witness.rf S.witness.co S.witness.sc wr other v hw
      have : WriteSource.initial = .event wr := hrf.1.trans hs
      cases this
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
      have hs := S.selected_of_write S.witness.rf S.witness.co S.witness.sc wr byte v hw
      have : WriteSource.initial = .event wr := hrf.1.trans hs
      cases this
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead g plain)
      faultFree := ExecutionCandidate.complete_faultFree _ S.hcomp
      ownership := S.ownership S.witness.rf S.witness.co S.witness.sc
      programPoints := S.programPoints_unique S.witness.rf S.witness.co S.witness.sc
      asyncIdentities := ExecutionGraph.PlainEvents.async_identities g plain
      asyncSlots := ExecutionGraph.PlainEvents.async_origins_unique g plain
      readsFromEndpoints := fun byte src rd h => ⟨h.2, by rw [h.1]; exact hsel_ex rd byte h.2⟩
      coherenceEndpoints := by rintro byte src tgt ⟨rfl, wr, v, rfl, hw⟩; exact ⟨⟨S.initial byte, rfl⟩, ⟨v, hw⟩⟩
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

/-- Joint non-vacuity for `fixedKernel` (`BUG-0065` after PR #3520):
for every valid layout, total initial memory, and 64-bit `(a, b)` satisfying `Pre`,
and every `MachineProfile`, there exists a `Consistent`, `Complete` execution. -/
theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory) (a b : Word64)
    (hpre : Pre p initial a b) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      Consistent e ∧ e.execution.Complete := by
  let exec : ExecutionCandidate (fixedKernel p profile initial) := ⟨fun _ => witnessOracle a b, fun _ => 35⟩
  have hlaunch := fixed_launch_events p profile initial hpre.noWrap hpre.aligned hpre.disjoint a b
    (witnessOracle a b) rfl rfl
  let S : WitnessSetup :=
    { prog := fixedProgram, p := p, profile := profile, initial := initial
      a := a, b := b, outLo := (fixedUmul128 a b).1, outHi := (fixedUmul128 a b).2
      sLo := 33, sHi := 34, sEx := 35, pre := hpre, hord := by decide
      exec := exec, hcomp := hlaunch.1, hev := hlaunch.2 }
  exact ⟨S.obs, ⟨fixed_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩, hlaunch.1⟩

/-- Mechanized counterexample for `buggyKernel` (`BUG-0065` pre-PR #3520):
on `0xffffffff * 0x100000000`, there exists a `Consistent`, `Complete` execution whose
observed global memory violates `Post`. -/
theorem buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (a b : Word64) (profile : MachineProfile),
      Pre p initial a b ∧
      ∃ e : ObservedExecution (buggyKernel p profile initial),
        Consistent e ∧ e.execution.Complete ∧ ¬ Post a b e.observe := by
  let initial := initialFor demoParams counterA counterB (fun _ => .bits 0)
  have hpre : Pre demoParams initial counterA counterB := demo_pre counterA counterB (fun _ => .bits 0)
  let profile : MachineProfile := { signedDivisionRounding := .towardZero }
  let exec : ExecutionCandidate (buggyKernel demoParams profile initial) :=
    ⟨fun _ => witnessOracle counterA counterB, fun _ => 31⟩
  have hlaunch := buggy_launch_events demoParams profile initial hpre.noWrap hpre.aligned hpre.disjoint
    counterA counterB (witnessOracle counterA counterB) rfl rfl
  let S : WitnessSetup :=
    { prog := buggyProgram, p := demoParams, profile := profile, initial := initial
      a := counterA, b := counterB
      outLo := (buggyUmul128 counterA counterB).1, outHi := (buggyUmul128 counterA counterB).2
      sLo := 29, sHi := 30, sEx := 31, pre := hpre, hord := by decide
      exec := exec, hcomp := hlaunch.1, hev := hlaunch.2 }
  refine ⟨demoParams, initial, counterA, counterB, profile, hpre, S.obs,
    ⟨buggy_admitted demoParams profile initial, ⟨S.witness, S.candidate_constraints⟩⟩, hlaunch.1, ?_⟩
  rintro ⟨lo, hi, hprod, hlo, hhi⟩
  have hlo_eq : lo = (buggyUmul128 counterA counterB).1 := by
    apply integerBytes_injective 8
    intro i
    have h1 : integerBytes 8 lo i = S.obs.observe ⟨2, i.val⟩ := (hlo i).symm
    have hlay := memory_global_buffer demoParams hpre.noWrap hpre.disjoint .outLo i.val i.isLt
    have h2 := S.obs.observe_allocated geometry.launch.device
      (BitVec.ofNat 64 (demoParams.base .outLo + i.val)) ⟨2, i.val⟩ hlay
    rw [h2] at h1
    simpa [S, WitnessSetup.obs, resultMemory, i.isLt] using h1
  have hhi_eq : hi = (buggyUmul128 counterA counterB).2 := by
    apply integerBytes_injective 8
    intro i
    have h1 : integerBytes 8 hi i = S.obs.observe ⟨3, i.val⟩ := (hhi i).symm
    have hlay := memory_global_buffer demoParams hpre.noWrap hpre.disjoint .outHi i.val i.isLt
    have h2 := S.obs.observe_allocated geometry.launch.device
      (BitVec.ofNat 64 (demoParams.base .outHi + i.val)) ⟨3, i.val⟩ hlay
    rw [h2] at h1
    simpa [S, WitnessSetup.obs, resultMemory, i.isLt] using h1
  rw [hlo_eq, hhi_eq] at hprod
  exact buggyUmul128_counterexample hprod

#print axioms fixed_joint_nonvacuity
#print axioms buggy_counterexample

end Cutlass.Bug0065Umul128
