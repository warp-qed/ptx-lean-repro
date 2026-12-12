import cutlass.PR3531ABitAndReduce.CorrectnessProof

namespace Cutlass.PR3531ABitAndReduce
open PTX.Model
set_option maxHeartbeats 400000

def witnessOracle (data : Nat → Byte8) : Oracle :=
  fun q => .scalar (.bits 8 (data q))

def resultMemory (initial : InitialMemory) (outByte : Byte8) : InitialMemory :=
  fun byte => if byte = ⟨1, 0⟩ then .bits outByte else initial byte

/-- Parametric witness setup supporting arbitrary runtime `p.nBits` (symbolic `O(N/8)` load list)
for both `fixedKernel` (`fixed_joint_nonvacuity`) and `buggyKernel` (`buggy_counterexample`). -/
private structure WitnessSetup where
  prog : List Instruction
  p : Params
  profile : MachineProfile
  initial : InitialMemory
  data : Nat → Byte8
  outByte : Byte8
  loads : List (Nat × Nat)
  sStore : Nat
  sEx : Nat
  pre : Pre p initial data
  hloads_k : ∀ e ∈ loads, e.1 < nBytes p.nBits
  hloads_gt3 : ∀ e ∈ loads, 3 < e.2
  hloads_ltStore : ∀ e ∈ loads, e.2 < sStore
  hloads_sorted : loads.Pairwise (fun a b => a.2 < b.2)
  h3ltStore : 3 < sStore
  hStoreLtEx : sStore < sEx
  exec : ExecutionCandidate ⟨prog, geometry, profile, memory p, initial⟩
  hcomp : exec.Complete
  hev : exec.events =
    [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] ++
    (loads.pmap (fun e he => loadInByteEvent p pre.ptrNoWrap e.1 (hloads_k e he) e.2 (data e.1))
      (fun _ h => h)) ++
    [storeOutByteEvent p pre.outNoWrap sStore outByte, exitEvent sEx]

private def WitnessSetup.kernel (S : WitnessSetup) : KernelLaunch :=
  ⟨S.prog, geometry, S.profile, memory S.p, S.initial⟩

private def WitnessSetup.obs (S : WitnessSetup) : ObservedExecution S.kernel :=
  ⟨S.exec, observationDomain S.p S.pre.ptrNoWrap S.pre.outNoWrap S.pre.disjoint,
    resultMemory S.initial S.outByte⟩

private def WitnessSetup.loadEvents (S : WitnessSetup) : List (Event SymbolicByte) :=
  S.loads.pmap (fun e he => loadInByteEvent S.p S.pre.ptrNoWrap e.1 (S.hloads_k e he) e.2 (S.data e.1))
    (fun _ h => h)

private theorem WitnessSetup.loadEvents_len (S : WitnessSetup) :
    S.loadEvents.length = S.loads.length := by
  simp [WitnessSetup.loadEvents]

private theorem WitnessSetup.loadEvents_getElem? (S : WitnessSetup) (j : Nat) (hj : j < S.loads.length) :
    ∃ (he : S.loads[j] ∈ S.loads),
      S.loadEvents[j]? = some (loadInByteEvent S.p S.pre.ptrNoWrap (S.loads[j]).1
        (S.hloads_k _ he) (S.loads[j]).2 (S.data (S.loads[j]).1)) := by
  refine ⟨List.getElem_mem hj, ?_⟩
  rw [List.getElem?_eq_getElem (by rw [S.loadEvents_len]; exact hj)]
  simp [WitnessSetup.loadEvents]

private def WitnessSetup.storeIdx (S : WitnessSetup) : Nat := 5 + S.loads.length
private def WitnessSetup.exitIdx (S : WitnessSetup) : Nat := 6 + S.loads.length
private def WitnessSetup.endIdx (S : WitnessSetup) : Nat := 7 + S.loads.length
private def WitnessSetup.pfxLen (S : WitnessSetup) : Nat := 8 + S.loads.length

private def WitnessSetup.selectedSource (S : WitnessSetup) (byte : PhysicalByte) : WriteSource :=
  if byte = ⟨1, 0⟩ then .event S.storeIdx else .initial

private def WitnessSetup.pfx (S : WitnessSetup) : List (Event SymbolicByte) :=
  [⟨.boundary geometry.launch, .boundary .kernelStart⟩,
   startEvent, paramPtrEvent S.p, paramNEvent S.p, paramOutEvent S.p] ++
  S.loadEvents ++
  [storeOutByteEvent S.p S.pre.outNoWrap S.sStore S.outByte,
   exitEvent S.sEx,
   ⟨.boundary geometry.launch, .boundary .kernelEnd⟩]

private theorem WitnessSetup.pfx_len (S : WitnessSetup) : S.pfx.length = S.pfxLen := by
  simp [WitnessSetup.pfx, WitnessSetup.pfxLen, S.loadEvents_len]; omega

private theorem WitnessSetup.obs_events (S : WitnessSetup) :
    S.obs.events =
      S.pfx ++ (observationSites S.p).map (fun site =>
        observerEvent geometry.launch site (resultMemory S.initial S.outByte site.physical)) := by
  simp only [WitnessSetup.obs, WitnessSetup.pfx, WitnessSetup.kernel, WitnessSetup.loadEvents,
    ObservedExecution.events, ObservedExecution.observerEvents, observationDomain, S.hev,
    List.append_assoc, List.cons_append, List.nil_append]

private noncomputable def WitnessSetup.witness (S : WitnessSetup) : ConsistencyWitness :=
  let base := S.obs.toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
  { rf := fun byte source read => source = S.selectedSource byte ∧ base.toByteGraph.readsByte read byte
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

private theorem WitnessSetup.pfx_getElem_cases (S : WitnessSetup) (id : Nat) (ev : Event SymbolicByte)
    (h : S.pfx[id]? = some ev) :
    (id = 0 ∧ ev = ⟨.boundary geometry.launch, .boundary .kernelStart⟩) ∨
    (id = 1 ∧ ev = startEvent) ∨
    (id = 2 ∧ ev = paramPtrEvent S.p) ∨
    (id = 3 ∧ ev = paramNEvent S.p) ∨
    (id = 4 ∧ ev = paramOutEvent S.p) ∨
    (∃ (h5 : 5 ≤ id) (hlt : id < 5 + S.loads.length)
      (he : S.loads[id - 5]'(by omega) ∈ S.loads),
        ev = loadInByteEvent S.p S.pre.ptrNoWrap (S.loads[id - 5]'(by omega)).1
          (S.hloads_k _ he) (S.loads[id - 5]'(by omega)).2 (S.data (S.loads[id - 5]'(by omega)).1)) ∨
    (id = S.storeIdx ∧ ev = storeOutByteEvent S.p S.pre.outNoWrap S.sStore S.outByte) ∨
    (id = S.exitIdx ∧ ev = exitEvent S.sEx) ∨
    (id = S.endIdx ∧ ev = ⟨.boundary geometry.launch, .boundary .kernelEnd⟩) := by
  have hid : id < S.pfxLen := by
    rw [← S.pfx_len]
    exact (List.getElem?_eq_some_iff.mp h).1
  by_cases h0 : id < 5
  · rw [WitnessSetup.pfx, List.append_assoc, List.getElem?_append_left (by simp; omega)] at h
    have hc : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h
      injection h with h; subst h; simp
  · by_cases h1 : id < 5 + S.loads.length
    · rw [WitnessSetup.pfx, List.append_assoc,
        List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp [S.loadEvents_len]; omega)] at h
      have hj : id - 5 < S.loads.length := by omega
      obtain ⟨he, hget⟩ := S.loadEvents_getElem? (id - 5) hj
      simp only [List.length_cons, List.length_nil] at h
      rw [hget] at h; injection h with h; subst h
      right; right; right; right; right; left
      exact ⟨by omega, h1, he, rfl⟩
    · rw [WitnessSetup.pfx, List.append_assoc,
        List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp [S.loadEvents_len]; omega)] at h
      simp only [List.length_cons, List.length_nil, S.loadEvents_len] at h
      have hc : id = S.storeIdx ∨ id = S.exitIdx ∨ id = S.endIdx := by
        unfold WitnessSetup.storeIdx WitnessSetup.exitIdx WitnessSetup.endIdx WitnessSetup.pfxLen at *; omega
      rcases hc with rfl | rfl | rfl
      · have hsub : S.storeIdx - 5 - S.loads.length = 0 := by unfold WitnessSetup.storeIdx; omega
        rw [hsub] at h; simp only [List.getElem?_cons_zero] at h; injection h with h; subst h
        right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩
      · have hsub : S.exitIdx - 5 - S.loads.length = 1 := by unfold WitnessSetup.exitIdx; omega
        rw [hsub] at h; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h; injection h with h; subst h
        right; right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩
      · have hsub : S.endIdx - 5 - S.loads.length = 2 := by unfold WitnessSetup.endIdx; omega
        rw [hsub] at h; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h; injection h with h; subst h
        right; right; right; right; right; right; right; right; exact ⟨rfl, rfl⟩

private theorem WitnessSetup.event_partition (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    (id < S.pfxLen ∧ S.pfx[id]? = some ev) ∨
    (S.pfxLen ≤ id ∧ ∃ site ∈ observationSites S.p,
      ev = observerEvent geometry.launch site (resultMemory S.initial S.outByte site.physical)) := by
  have he' : S.obs.events[id]? = some ev := he
  by_cases hi : id < S.pfxLen
  · left
    refine ⟨hi, ?_⟩
    rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; exact hi)] at he'
    exact he'
  · right
    refine ⟨by omega, ?_⟩
    rw [S.obs_events, List.getElem?_append_right (by rw [S.pfx_len]; omega)] at he'
    obtain ⟨site, hs, heq⟩ := List.mem_map.mp (List.mem_of_getElem? he')
    exact ⟨site, hs, heq.symm⟩

private theorem WitnessSetup.plain (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).PlainEvents := by
  intro id ev he
  rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨_, _, _, rfl⟩
  · rcases S.pfx_getElem_cases id ev hp with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [PlainEvent, startEvent, paramPtrEvent, paramNEvent, paramOutEvent,
        loadInByteEvent, storeOutByteEvent, exitEvent]
  · simp [PlainEvent, observerEvent]

private theorem WitnessSetup.no_release (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (ev : Event SymbolicByte)
    (he : (S.obs.toGraph rf co sc).event? id = some ev) :
    ev.hasRelease = false := by
  rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨_, _, _, rfl⟩
  · rcases S.pfx_getElem_cases id ev hp with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [Event.hasRelease, startEvent, paramPtrEvent, paramNEvent, paramOutEvent,
        loadInByteEvent, storeOutByteEvent, exitEvent]
  · simp [Event.hasRelease, observerEvent]

private theorem WitnessSetup.ownership (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).eventOwnership := by
  intro id ev he
  rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨_, _, _, rfl⟩
  · rcases S.pfx_getElem_cases id ev hp with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [Event.ownershipOK, Event.memory?, EventOrigin.participant,
        startEvent, paramPtrEvent, paramNEvent, paramOutEvent,
        loadInByteEvent, storeOutByteEvent, exitEvent]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

private def WitnessSetup.instAt (S : WitnessSetup) (id : Nat) : Nat :=
  if id = 1 then 0
  else if id = 2 then 1
  else if id = 3 then 2
  else if id = 4 then 3
  else if h : 5 ≤ id ∧ id < 5 + S.loads.length then (S.loads[id - 5]'(by omega)).2
  else if id = S.storeIdx then S.sStore
  else if id = S.exitIdx then S.sEx
  else 0

private theorem WitnessSetup.instAt_strictMono (S : WitnessSetup) {x y : Nat}
    (hx1 : 1 ≤ x) (hx2 : x ≤ S.exitIdx) (hy1 : 1 ≤ y) (hy2 : y ≤ S.exitIdx)
    (hlt : x < y) : S.instAt x < S.instAt y := by
  have hpair : ∀ i j (hi : i < S.loads.length) (hj : j < S.loads.length),
      i < j → (S.loads[i]).2 < (S.loads[j]).2 := by
    intro i j hi hj hij
    exact (List.pairwise_iff_getElem.mp S.hloads_sorted) i j hi hj hij
  have hgt3 : ∀ i (hi : i < S.loads.length), 3 < (S.loads[i]).2 :=
    fun i hi => S.hloads_gt3 _ (List.getElem_mem hi)
  have hltS : ∀ i (hi : i < S.loads.length), (S.loads[i]).2 < S.sStore :=
    fun i hi => S.hloads_ltStore _ (List.getElem_mem hi)
  have h3ltS := S.h3ltStore
  have hSltE := S.hStoreLtEx
  unfold WitnessSetup.instAt WitnessSetup.storeIdx WitnessSetup.exitIdx at *
  split_ifs
  all_goals try omega
  all_goals
    try (have := hgt3 (y - 5) (by omega); omega)
    try (have := hltS (x - 5) (by omega); omega)
    try (have := hpair (x - 5) (y - 5) (by omega) (by omega) (by omega); omega)

private theorem WitnessSetup.programPoint_cases (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (pt : ProgramPoint)
    (h : (S.obs.toGraph rf co sc).programPoint id = some pt) :
    1 ≤ id ∧ id ≤ S.exitIdx ∧ pt = ⟨thread0, S.instAt id, 0, 0⟩ := by
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.programPoint, he] at h
  | some ev =>
    have hp' : ev.programPoint = some pt := by simpa [ExecutionGraph.programPoint, he] using h
    rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨_, _, _, rfl⟩
    · rcases S.pfx_getElem_cases id ev hp with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨h5, hlt, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [Event.programPoint, EventOrigin.programPoint] at hp'
      · simp [startEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        exact ⟨by omega, by unfold WitnessSetup.exitIdx; omega, by simp [WitnessSetup.instAt]⟩
      · simp [paramPtrEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        exact ⟨by omega, by unfold WitnessSetup.exitIdx; omega, by simp [WitnessSetup.instAt]⟩
      · simp [paramNEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        exact ⟨by omega, by unfold WitnessSetup.exitIdx; omega, by simp [WitnessSetup.instAt]⟩
      · simp [paramOutEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        exact ⟨by omega, by unfold WitnessSetup.exitIdx; omega, by simp [WitnessSetup.instAt]⟩
      · simp [loadInByteEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        refine ⟨by omega, by unfold WitnessSetup.exitIdx; omega, ?_⟩
        simp only [WitnessSetup.instAt, show id ≠ 1 by omega, show id ≠ 2 by omega,
          show id ≠ 3 by omega, show id ≠ 4 by omega, ite_false]
        rw [dite_eq_left ⟨h5, hlt⟩]
      · simp [storeOutByteEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        refine ⟨by unfold WitnessSetup.storeIdx; omega, by unfold WitnessSetup.storeIdx WitnessSetup.exitIdx; omega, ?_⟩
        unfold WitnessSetup.instAt WitnessSetup.storeIdx
        simp only [show 5 + S.loads.length ≠ 1 by omega, show 5 + S.loads.length ≠ 2 by omega,
          show 5 + S.loads.length ≠ 3 by omega, show 5 + S.loads.length ≠ 4 by omega,
          ite_false, ite_true]
        rw [dite_eq_right (by omega)]
      · simp [exitEvent, Event.programPoint, EventOrigin.programPoint] at hp'; subst hp'
        refine ⟨by unfold WitnessSetup.exitIdx; omega, le_refl _, ?_⟩
        unfold WitnessSetup.instAt WitnessSetup.storeIdx WitnessSetup.exitIdx
        simp only [show 6 + S.loads.length ≠ 1 by omega, show 6 + S.loads.length ≠ 2 by omega,
          show 6 + S.loads.length ≠ 3 by omega, show 6 + S.loads.length ≠ 4 by omega,
          show 6 + S.loads.length ≠ 5 + S.loads.length by omega, ite_false, ite_true]
        rw [dite_eq_right (by omega)]
      · simp [Event.programPoint, EventOrigin.programPoint] at hp'
    · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hp'

private theorem WitnessSetup.programPoints_unique (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).uniqueProgramPoints := by
  intro i j pt hi hj
  obtain ⟨hi1, hi2, rfl⟩ := S.programPoint_cases rf co sc i pt hi
  obtain ⟨hj1, hj2, heq⟩ := S.programPoint_cases rf co sc j _ hj
  have hinst : S.instAt i = S.instAt j := by injection heq
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (Nat.ne_of_lt (S.instAt_strictMono hi1 hi2 hj1 hj2 hlt) hinst)
  · rfl
  · exact False.elim (Nat.ne_of_gt (S.instAt_strictMono hj1 hj2 hi1 hi2 hgt) hinst)

private theorem WitnessSetup.po_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : (S.obs.toGraph rf co sc).po x y) : x < y := by
  obtain ⟨px, py, hpx, hpy, _, hlt⟩ := h
  obtain ⟨hx1, hx2, rfl⟩ := S.programPoint_cases rf co sc x px hpx
  obtain ⟨hy1, hy2, rfl⟩ := S.programPoint_cases rf co sc y py hpy
  have hlti : S.instAt x < S.instAt y := by
    rcases hlt with h1 | ⟨_, h2⟩
    · exact h1
    · dsimp only at h2; omega
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact False.elim (Nat.lt_irrefl _ hlti)
  · have := S.instAt_strictMono hy1 hy2 hx1 hx2 hyx; omega

private theorem WitnessSetup.completion_forward (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (h : (S.obs.toGraph rf co sc).completionSW x y) : x < y := by
  have hev_id : ∀ id ev,
      (S.obs.toGraph rf co sc).event? id = some ev →
      (ev.kind = .threadExit → id = S.exitIdx) ∧
      (ev.kind = .boundary .kernelEnd → id = S.endIdx) ∧
      (ev.kind = .boundary .kernelStart → id = 0) ∧
      (ev.kind = .threadStart → id = 1) ∧
      (∀ l a', ev.origin = .observer l a' → S.pfxLen ≤ id) := by
    intro id ev he
    rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨hi, _, _, rfl⟩
    · rcases S.pfx_getElem_cases id ev hp with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨_, _, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [startEvent, paramPtrEvent, paramNEvent, paramOutEvent,
          loadInByteEvent, storeOutByteEvent, exitEvent]
    · simp [observerEvent, hi]
  rcases h with
    ⟨ex, ey, _, _, hx, hy, _, hkx, _, hky, _⟩ |
    ⟨ex, ey, _, _, hx, hy, _, hkx, hox, _⟩ |
    ⟨ex, ey, _, _, hx, hy, _, hkx, _, hky, _⟩ |
    ⟨ex, _, _, _, _, _, _, hx, _, hasync, _, _, _⟩
  · have h1 := (hev_id x ex hx).1 hkx
    have h2 := (hev_id y ey hy).2.1 hky
    unfold WitnessSetup.exitIdx WitnessSetup.endIdx at *; omega
  · have h1 := (hev_id x ex hx).2.1 hkx
    have h2 := (hev_id y ey hy).2.2.2.2 _ _ hox
    unfold WitnessSetup.endIdx WitnessSetup.pfxLen at *; omega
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
    id = S.storeIdx ∧ byte = ⟨1, 0⟩ ∧ v = .bits S.outByte := by
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨_, _, _, rfl⟩
    · rcases S.pfx_getElem_cases id ev hp with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨_, _, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        simp [startEvent, paramPtrEvent, paramNEvent, paramOutEvent,
          loadInByteEvent, storeOutByteEvent, exitEvent, Event.memory?] at hm
        try (subst hm; cases hwr)
      change (globalOutByteAccess S.p S.pre.outNoWrap S.outByte).atPhysical (memory S.p).layout byte v at hph
      rw [globalOutByte_atPhysical_iff S.p S.pre.outNoWrap S.pre.disjoint] at hph
      exact ⟨rfl, hph.1, hph.2⟩
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hwr

private theorem WitnessSetup.write_out (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (S.obs.toGraph rf co sc).toByteGraph.writes S.storeIdx ⟨1, 0⟩ (.bits S.outByte) := by
  have he : (S.obs.toGraph rf co sc).event? S.storeIdx =
      some (storeOutByteEvent S.p S.pre.outNoWrap S.sStore S.outByte) := by
    change S.obs.events[S.storeIdx]? = _
    rw [S.obs_events, List.getElem?_append_left (by rw [S.pfx_len]; unfold WitnessSetup.storeIdx WitnessSetup.pfxLen; omega)]
    rw [WitnessSetup.pfx, List.append_assoc,
      List.getElem?_append_right (by simp; unfold WitnessSetup.storeIdx; omega),
      List.getElem?_append_right (by simp [S.loadEvents_len]; unfold WitnessSetup.storeIdx; omega)]
    have hsub : S.storeIdx - 5 - S.loads.length = 0 := by unfold WitnessSetup.storeIdx; omega
    simp only [List.length_cons, List.length_nil, S.loadEvents_len, hsub, List.getElem?_cons_zero]
  refine ⟨_, by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, storeOutByteEvent, Event.memory?]; rfl,
    _, rfl, ?_⟩
  change (globalOutByteAccess S.p S.pre.outNoWrap S.outByte).atPhysical (memory S.p).layout ⟨1, 0⟩ _
  rw [globalOutByte_atPhysical_iff S.p S.pre.outNoWrap S.pre.disjoint]
  exact ⟨rfl, rfl⟩

private theorem WitnessSetup.writes_unique (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : (S.obs.toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : (S.obs.toGraph rf co sc).toByteGraph.writes y byte vy) :
    x = y ∧ vx = vy := by
  obtain ⟨rfl, _, rfl⟩ := S.write_cases rf co sc x byte vx hx
  obtain ⟨rfl, _, rfl⟩ := S.write_cases rf co sc y byte vy hy
  exact ⟨rfl, rfl⟩

private theorem WitnessSetup.selected_of_write (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hw : (S.obs.toGraph rf co sc).toByteGraph.writes id byte v) :
    S.selectedSource byte = .event id := by
  obtain ⟨rfl, rfl, _⟩ := S.write_cases rf co sc id byte v hw
  simp [WitnessSetup.selectedSource]

private theorem WitnessSetup.read_values (S : WitnessSetup)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (v : SymbolicByte)
    (hr : (S.obs.toGraph rf co sc).toByteGraph.reads id byte v) :
    (S.selectedSource byte = .initial ∧ S.initial byte = v) ∨
    (∃ w, S.selectedSource byte = .event w ∧ w < id ∧
      (S.obs.toGraph rf co sc).toByteGraph.writes w byte v) := by
  obtain ⟨op, hop, acc, hrd, hph⟩ := hr
  cases he : (S.obs.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases S.event_partition rf co sc id ev he with ⟨_, hp⟩ | ⟨hi, site, hs, rfl⟩
    · rcases S.pfx_getElem_cases id ev hp with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨h5, hlt, he_mem, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        simp [startEvent, paramPtrEvent, paramNEvent, paramOutEvent,
          loadInByteEvent, storeOutByteEvent, exitEvent, Event.memory?] at hm
        try (subst hm; cases hrd)
      · change (paramPtrAccess S.p).atPhysical (memory S.p).layout byte v at hph
        rw [paramPtr_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [WitnessSetup.selectedSource], S.pre.parameterBytes ⟨i.val, by omega⟩⟩
      · change (paramNAccess S.p).atPhysical (memory S.p).layout byte v at hph
        rw [paramN_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [WitnessSetup.selectedSource], S.pre.parameterBytes ⟨8 + i.val, by omega⟩⟩
      · change (paramOutAccess S.p).atPhysical (memory S.p).layout byte v at hph
        rw [paramOut_atPhysical_iff] at hph; obtain ⟨i, rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [WitnessSetup.selectedSource], S.pre.parameterBytes ⟨16 + i.val, by omega⟩⟩
      · change (globalInByteAccess S.p S.pre.ptrNoWrap (S.loads[id - 5]).1
          (S.hloads_k _ he_mem) (S.data (S.loads[id - 5]).1)).atPhysical (memory S.p).layout byte v at hph
        rw [globalInByte_atPhysical_iff] at hph; obtain ⟨rfl, rfl⟩ := hph
        exact Or.inl ⟨by simp [WitnessSetup.selectedSource], S.pre.inputBytes _ (S.hloads_k _ he_mem)⟩
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hrd
      have hres := (observationDomain S.p S.pre.ptrNoWrap S.pre.outNoWrap S.pre.disjoint).resolved site hs
      obtain ⟨rfl, rfl⟩ := observer_access_physical_unique (memory S.p).layout site
        (resultMemory S.initial S.outByte site.physical) byte v hres hph
      by_cases h1 : site.physical = ⟨1, 0⟩
      · rw [h1]
        refine Or.inr ⟨S.storeIdx, by simp [WitnessSetup.selectedSource],
          by unfold WitnessSetup.storeIdx WitnessSetup.pfxLen at *; omega, ?_⟩
        simpa [resultMemory] using S.write_out rf co sc
      · exact Or.inl ⟨by simp [WitnessSetup.selectedSource, h1], by simp [resultMemory, h1]⟩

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
  have hsel_ex : ∀ rd byte, g.toByteGraph.readsByte rd byte →
      g.toByteGraph.sourceExists byte (S.selectedSource byte) := by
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
      exact ⟨S.selectedSource byte, hsel_ex rd byte hr, ⟨rfl, hr⟩, fun _ hs => hs.1⟩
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

/-! ### Instantiating `WitnessSetup` for Fixed (Parametric `N`) and Buggy (`N = 8`) -/

private def fixedLoopLoads : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => fixedLoopLoads k ++ [(k, 13 + 7 * k)]

private def fixedLoads (nBits : Nat) : List (Nat × Nat) :=
  fixedLoopLoads (nBits / 8) ++ (if nBits % 8 = 0 then [] else [(nBits / 8, fixedTailLoadInst nBits)])

private theorem fixedLoopLoads_mem (m : Nat) (e : Nat × Nat) :
    e ∈ fixedLoopLoads m ↔ ∃ k, k < m ∧ e = (k, 13 + 7 * k) := by
  induction m with
  | zero => simp [fixedLoopLoads]
  | succ m ih =>
    simp only [fixedLoopLoads, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, by omega, rfl⟩
      · exact ⟨m, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkm : k < m
      · exact Or.inl ⟨k, hkm, rfl⟩
      · have : k = m := by omega
        subst this; exact Or.inr rfl

private theorem fixedLoopLoads_sorted (m : Nat) :
    (fixedLoopLoads m).Pairwise (fun a b => a.2 < b.2) := by
  induction m with
  | zero => simp [fixedLoopLoads]
  | succ m ih =>
    simp only [fixedLoopLoads]
    rw [List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [fixedLoopLoads_mem] at ha
    simp only [List.mem_singleton] at hb
    obtain ⟨k, hk, rfl⟩ := ha; subst hb
    dsimp only; omega

private theorem fixedLoopLoads_pmap (p : Params) (ptrNoWrap : p.ptrPtr + nBytes p.nBits ≤ 2^64)
    (data : Nat → Byte8) (m : Nat) (hm : m ≤ nBytes p.nBits)
    (P : Nat × Nat → Prop) (hP : ∀ e ∈ fixedLoopLoads m, P e)
    (hk : ∀ e, P e → e.1 < nBytes p.nBits) :
    (fixedLoopLoads m).pmap (fun e he => loadInByteEvent p ptrNoWrap e.1 (hk e he) e.2 (data e.1))
      hP = fixedLoopEvents p ptrNoWrap data m := by
  induction m with
  | zero => simp [fixedLoopLoads, fixedLoopEvents]
  | succ m ih =>
    have hm' : m < nBytes p.nBits := by omega
    simp only [fixedLoopLoads, fixedLoopEvents, hm', dite_true, List.pmap_append]
    rw [ih (by omega) (fun e he => hP e (List.mem_append_left _ he))]
    simp [List.pmap]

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

/-- Joint non-vacuity for `fixedKernel` (`PR-3531-a`, post-PR #3531):
for EVERY runtime bit count `p.nBits ≥ 1` (`p.nBits + 7 < 2^32`), EVERY valid layout,
EVERY packed byte input `data`, and EVERY `MachineProfile`, there exists a `Consistent`,
`Complete` execution. -/
theorem fixed_joint_nonvacuity (p : Params) (initial : InitialMemory) (data : Nat → Byte8)
    (hpre : Pre p initial data) (profile : MachineProfile) :
    ∃ e : ObservedExecution (fixedKernel p profile initial),
      Consistent e ∧ e.execution.Complete := by
  let exec : ExecutionCandidate (fixedKernel p profile initial) :=
    ⟨fun _ => witnessOracle data, fun _ => fixedFuel p.nBits⟩
  have hrun := fixed_run_forward p hpre.nBound hpre.ptrNoWrap hpre.outNoWrap hpre.disjoint
    profile (witnessOracle data) data (fun _ _ => rfl)
  have hcomp : exec.Complete := by
    intro c
    have hc : c = coord0 := coord_eq_coord0 c
    subst hc; exact hrun.1
  have hev_exec : exec.events = fixedEvents p hpre.ptrNoWrap hpre.outNoWrap data := by
    have hall : geometry.threadCoords = [coord0] := by decide
    simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
      ExecutionCandidate.finalState, fixedKernel, exec, hall,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hrun.2
  have hloads_k : ∀ e ∈ fixedLoads p.nBits, e.1 < nBytes p.nBits := by
    intro e he
    simp only [fixedLoads, List.mem_append] at he
    rcases he with hl | hr
    · rw [fixedLoopLoads_mem] at hl; obtain ⟨k, hk, rfl⟩ := hl; unfold nBytes; omega
    · split_ifs at hr with hrem
      · cases hr
      · simp only [List.mem_singleton] at hr; subst hr; unfold nBytes; omega
  have hloads_gt3 : ∀ e ∈ fixedLoads p.nBits, 3 < e.2 := by
    intro e he
    simp only [fixedLoads, List.mem_append] at he
    rcases he with hl | hr
    · rw [fixedLoopLoads_mem] at hl; obtain ⟨k, _, rfl⟩ := hl; dsimp only; omega
    · split_ifs at hr with hrem
      · cases hr
      · simp only [List.mem_singleton] at hr; subst hr
        unfold fixedTailLoadInst fixedLoopExitInst; split_ifs <;> omega
  have hloads_ltStore : ∀ e ∈ fixedLoads p.nBits, e.2 < fixedStoreInst p.nBits := by
    intro e he
    simp only [fixedLoads, List.mem_append] at he
    rcases he with hl | hr
    · rw [fixedLoopLoads_mem] at hl; obtain ⟨k, hk, rfl⟩ := hl
      dsimp only; unfold fixedStoreInst fixedLoopExitInst
      split_ifs <;> omega
    · split_ifs at hr with hrem
      · cases hr
      · simp only [List.mem_singleton] at hr; subst hr
        dsimp only; unfold fixedTailLoadInst fixedStoreInst fixedLoopExitInst
        rw [ite_eq_right hrem]; split_ifs <;> omega
  have hloads_sorted : (fixedLoads p.nBits).Pairwise (fun a b => a.2 < b.2) := by
    unfold fixedLoads
    rw [List.pairwise_append]
    refine ⟨fixedLoopLoads_sorted _, ?_, ?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      rw [fixedLoopLoads_mem] at ha; obtain ⟨k, hk, rfl⟩ := ha
      split_ifs at hb with hrem
      · cases hb
      · simp only [List.mem_singleton] at hb; subst hb
        dsimp only; unfold fixedTailLoadInst fixedLoopExitInst
        split_ifs <;> omega
  have hpmap : (fixedLoads p.nBits).pmap
      (fun e he => loadInByteEvent p hpre.ptrNoWrap e.1 (hloads_k e he) e.2 (data e.1)) (fun _ h => h) =
      fixedLoopEvents p hpre.ptrNoWrap data (p.nBits / 8) ++
        (if hrem : p.nBits % 8 = 0 then []
         else [loadInByteEvent p hpre.ptrNoWrap (p.nBits / 8)
           (by unfold nBytes; omega) (fixedTailLoadInst p.nBits) (data (p.nBits / 8))]) := by
    unfold fixedLoads
    rw [List.pmap_append]
    congr 1
    · exact fixedLoopLoads_pmap p hpre.ptrNoWrap data (p.nBits / 8) (by unfold nBytes; omega)
        (fun e => e ∈ fixedLoads p.nBits) (fun e he => List.mem_append_left _ he) hloads_k
    · by_cases hrem : p.nBits % 8 = 0
      · simp [hrem]
      · simp [hrem]
  have hev_setup : exec.events =
      [startEvent, paramPtrEvent p, paramNEvent p, paramOutEvent p] ++
      ((fixedLoads p.nBits).pmap
        (fun e he => loadInByteEvent p hpre.ptrNoWrap e.1 (hloads_k e he) e.2 (data e.1)) (fun _ h => h)) ++
      [storeOutByteEvent p hpre.outNoWrap (fixedStoreInst p.nBits)
        (if fixedResultBool p.nBits data then 1#8 else 0#8),
       exitEvent (fixedExitInst p.nBits)] := by
    rw [hev_exec, hpmap]
    simp [fixedEvents, List.append_assoc]
  let S : WitnessSetup :=
    { prog := fixedProgram, p := p, profile := profile, initial := initial
      data := data, outByte := if fixedResultBool p.nBits data then 1#8 else 0#8
      loads := fixedLoads p.nBits
      sStore := fixedStoreInst p.nBits, sEx := fixedExitInst p.nBits
      pre := hpre, hloads_k := hloads_k, hloads_gt3 := hloads_gt3
      hloads_ltStore := hloads_ltStore, hloads_sorted := hloads_sorted
      h3ltStore := by unfold fixedStoreInst fixedLoopExitInst; split_ifs <;> omega
      hStoreLtEx := by unfold fixedExitInst; omega
      exec := exec, hcomp := hcomp, hev := hev_setup }
  exact ⟨S.obs, ⟨fixed_admitted p profile initial, ⟨S.witness, S.candidate_constraints⟩⟩, hcomp⟩

/-- Mechanized counterexample for `buggyKernel` (`PR-3531-a`, pre-PR #3531):
on `N = 8` with byte `0x01` (only bit 0 set, bits 1..7 clear), `buggyKernel` has a
`Consistent`, `Complete` execution whose observed output byte is `1`, violating `Post` (`0`). -/
theorem buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (data : Nat → Byte8) (profile : MachineProfile),
      Pre p initial data ∧
      ∃ e : ObservedExecution (buggyKernel p profile initial),
        Consistent e ∧ e.execution.Complete ∧ ¬ Post p data e.observe := by
  let initial := initialFor buggyDemoParams buggyDemoData (fun _ => .bits 0)
  have hpre : Pre buggyDemoParams initial buggyDemoData := by
    apply pre_initialFor
    · decide
    · decide
    · decide
    · decide
    · left; decide
  let profile : MachineProfile := { signedDivisionRounding := .towardZero }
  let exec : ExecutionCandidate (buggyKernel buggyDemoParams profile initial) :=
    ⟨fun _ => witnessOracle buggyDemoData, fun _ => 23⟩
  have hrun := buggy_demo_forward profile (witnessOracle buggyDemoData) rfl
  have hcomp : exec.Complete := by
    intro c
    have hc : c = coord0 := coord_eq_coord0 c
    subst hc; exact hrun.1
  have hev_exec : exec.events =
      [startEvent, paramPtrEvent buggyDemoParams, paramNEvent buggyDemoParams, paramOutEvent buggyDemoParams] ++
      ([(0, 12)].pmap (fun e he => loadInByteEvent buggyDemoParams hpre.ptrNoWrap e.1
        (by simp only [List.mem_singleton] at he; subst he; decide) e.2 (buggyDemoData e.1))
        (fun _ h => h)) ++
      [storeOutByteEvent buggyDemoParams hpre.outNoWrap 22 1#8, exitEvent 23] := by
    have hall : geometry.threadCoords = [coord0] := by decide
    simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
      ExecutionCandidate.finalState, buggyKernel, exec, hall,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simpa [buggyDemoEvents, buggyDemoData] using hrun.2
  let S : WitnessSetup :=
    { prog := buggyProgram, p := buggyDemoParams, profile := profile, initial := initial
      data := buggyDemoData, outByte := 1#8
      loads := [(0, 12)], sStore := 22, sEx := 23
      pre := hpre
      hloads_k := by intro e he; simp only [List.mem_singleton] at he; subst he; decide
      hloads_gt3 := by intro e he; simp only [List.mem_singleton] at he; subst he; decide
      hloads_ltStore := by intro e he; simp only [List.mem_singleton] at he; subst he; decide
      hloads_sorted := List.pairwise_singleton _ _
      h3ltStore := by decide
      hStoreLtEx := by decide
      exec := exec, hcomp := hcomp, hev := hev_exec }
  refine ⟨buggyDemoParams, initial, buggyDemoData, profile, hpre, S.obs,
    ⟨buggy_admitted buggyDemoParams profile initial, ⟨S.witness, S.candidate_constraints⟩⟩, hcomp, ?_⟩
  intro hpost
  have hlay := memory_global_outRes buggyDemoParams hpre.outNoWrap hpre.disjoint
  have hobs := S.obs.observe_allocated geometry.launch.device
    (BitVec.ofNat 64 buggyDemoParams.outPtr) ⟨1, 0⟩ hlay
  have hval : S.obs.observe ⟨1, 0⟩ = .bits 1#8 := by
    rw [hobs]; simp [S, WitnessSetup.obs, resultMemory]
  unfold Post at hpost
  change S.obs.observe ⟨1, 0⟩ = .bits (if allBitsSet buggyDemoParams.nBits buggyDemoData then 1#8 else 0#8) at hpost
  rw [hval] at hpost
  have hall_false : allBitsSet buggyDemoParams.nBits buggyDemoData = false := by
    unfold allBitsSet buggyDemoParams demoParams buggyDemoData
    decide
  rw [hall_false] at hpost
  cases hpost

end Cutlass.PR3531ABitAndReduce
