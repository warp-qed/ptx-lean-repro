import cutlass.Bug0018PipelineTail.FixedWitnessProof

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Buggy Counterexample (`demoParams`, `kTiles = 1`, stale `smem[1] = 1`) -/

private def buggyA : Fin 16 → Word32 := fun _ => 0#32

private def buggyOther : InitialMemory := fun byte =>
  if byte.allocation = 3 ∧ byte.offset = 4 then .bits 1 else .bits 0

private def buggyInitial : InitialMemory :=
  initialFor demoParams buggyA buggyOther

private theorem buggy_pre : Pre demoParams buggyInitial buggyA :=
  pre_initialFor demoParams buggyA buggyOther
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem buggy_smem1_initial (b : Fin 4) :
    buggyInitial ⟨3, 4 + b.val⟩ = integerBytes 4 1#32 b := by
  fin_cases b <;>
    simp [buggyInitial, initialFor, buggyOther, integerBytes, bitBytes]

private def buggyOracle : ThreadCoord geometry → Oracle := fun c =>
  if c.localThread.x.val = 0 then
    fun _ => .scalar (.bits 32 0#32)
  else
    fun q =>
      if q = 0 then .scalar (.bits 32 1#32)
      else if q = 1 then .scalar (.bits 32 0#32)
      else .scalar (.bits 32 1#32)

private def buggySteps : ThreadCoord geometry → Nat := fun c =>
  if c.localThread.x.val = 0 then 27 else 22

private def buggyExec (profile : MachineProfile) :
    ExecutionCandidate (buggyKernel demoParams profile buggyInitial) :=
  ⟨buggyOracle, buggySteps⟩

private theorem buggyExec_complete (profile : MachineProfile) :
    (buggyExec profile).Complete := by
  intro c
  rcases threadCoord_cases c with rfl | rfl
  · exact (buggy_producer_demo_forward profile (buggyOracle (coord tid0)) 0#32
      (by simp [buggyOracle, coord, tid0])).1
  · exact (buggy_consumer_demo_forward profile (buggyOracle (coord tid1)) 0#32 1#32
      (by simp [buggyOracle, coord, tid1])
      (by simp [buggyOracle, coord, tid1])
      (by simp [buggyOracle, coord, tid1])).1

private theorem buggyExec_events (profile : MachineProfile) :
    (buggyExec profile).events =
      buggyProducerDemoEvents 0#32 ++ buggyConsumerDemoEvents 0#32 1#32 := by
  have hthreads : geometry.threadCoords = [coord tid0, coord tid1] := by decide
  simp only [ExecutionCandidate.events, ExecutionCandidate.threadEvents,
    ExecutionCandidate.finalState, buggyKernel, hthreads, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, buggyExec, buggySteps]
  have h0 := (buggy_producer_demo_forward profile (buggyOracle (coord tid0)) 0#32
    (by simp [buggyOracle, coord, tid0])).2
  have h1 := (buggy_consumer_demo_forward profile (buggyOracle (coord tid1)) 0#32 1#32
    (by simp [buggyOracle, coord, tid1])
    (by simp [buggyOracle, coord, tid1])
    (by simp [buggyOracle, coord, tid1])).2
  change (MachineState.run buggyProgram geometry (coord tid0) profile (memory demoParams)
      (buggyOracle (coord tid0)) 27).events ++
    (MachineState.run buggyProgram geometry (coord tid1) profile (memory demoParams)
      (buggyOracle (coord tid1)) 22).events = _
  rw [h0, h1]

private def buggyObs (profile : MachineProfile) :
    ObservedExecution (buggyKernel demoParams profile buggyInitial) where
  execution := buggyExec profile
  domain := observationDomain demoParams (by decide) (by decide) (by decide)
  observed := resultMemory buggyInitial 1#32

private def buggyUniqueWriter (byte : PhysicalByte) : Option Nat :=
  if byte.allocation = 3 ∧ byte.offset < 4 then some 6
  else if byte.allocation = 3 ∧ 64 ≤ byte.offset ∧ byte.offset < 68 then some 7
  else if byte.allocation = 2 ∧ byte.offset < 4 then some 16
  else none

private def buggyKernelStartEv : Event SymbolicByte :=
  ⟨.boundary geometry.launch, .boundary .kernelStart⟩

private def buggyKernelEndEv : Event SymbolicByte :=
  ⟨.boundary geometry.launch, .boundary .kernelEnd⟩

private def buggyPfxList : List (Event SymbolicByte) :=
  [buggyKernelStartEv] ++
  buggyProducerDemoEvents 0#32 ++
  buggyConsumerDemoEvents 0#32 1#32 ++
  [buggyKernelEndEv]

private theorem buggyPfxList_length : buggyPfxList.length = 19 := rfl

private theorem buggyObs_events_eq (profile : MachineProfile) :
    (buggyObs profile).events =
      buggyPfxList ++
      (observationSites demoParams).map (fun site =>
        observerEvent geometry.launch site (resultMemory buggyInitial 1#32 site.physical)) := by
  simp only [ObservedExecution.events, ObservedExecution.observerEvents, buggyObs,
    observationDomain, buggyPfxList, buggyKernelStartEv, buggyKernelEndEv]
  rw [buggyExec_events]
  simp only [buggyKernel, List.append_assoc]

private def buggyEventAt (i : Fin 19) : Event SymbolicByte :=
  match i.val with
  | 0 => buggyKernelStartEv
  | 1 => startEvent tid0
  | 2 => param64Event demoParams tid0 0 1
  | 3 => param64Event demoParams tid0 1 2
  | 4 => param32Event demoParams tid0 3
  | 5 => loadGlobalU32Event tid0 demoParams.aBase (by decide) 14 0#32
  | 6 => storeSharedU32Event tid0 weakAttrs 0 (by decide) 17 0#32
  | 7 => storeSharedU32Event tid0 relAttrs 64 (by decide) 24 1#32
  | 8 => exitEvent tid0 27
  | 9 => startEvent tid1
  | 10 => param64Event demoParams tid1 0 1
  | 11 => param64Event demoParams tid1 1 2
  | 12 => param32Event demoParams tid1 3
  | 13 => loadSharedU32Event tid1 acqAttrs 64 (by decide) 12 1#32
  | 14 => loadSharedU32Event tid1 weakAttrs 0 (by decide) 15 0#32
  | 15 => loadSharedU32Event tid1 weakAttrs 4 (by decide) 18 1#32
  | 16 => storeGlobalU32Event tid1 demoParams.outBase (by decide) 21 (1#32 + 0#32)
  | 17 => exitEvent tid1 22
  | _ => buggyKernelEndEv

private theorem buggyPfxList_getElem? (i : Fin 19) :
    buggyPfxList[i.val]? = some (buggyEventAt i) := by
  fin_cases i <;> rfl

private noncomputable def buggyWitness (profile : MachineProfile) : ConsistencyWitness :=
  let base := (buggyObs profile).toGraph (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ => False)
  { rf := fun byte src rd =>
      base.toByteGraph.readsByte rd byte ∧
      src = match buggyUniqueWriter byte with | none => .initial | some wid => .event wid
    co := uniqueWriterCO buggyUniqueWriter
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := ExecutionGraph.emptyMBarrierMatching
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

private theorem buggy_graph_event?_of_fin (profile : MachineProfile) (i : Fin 19) :
    ((buggyWitness profile).graph (.single (buggyObs profile))).event? i.val =
      some (buggyEventAt i) := by
  change (buggyObs profile).events[i.val]? = _
  rw [buggyObs_events_eq, List.getElem?_append_left (by rw [buggyPfxList_length]; exact i.isLt)]
  exact buggyPfxList_getElem? i

private theorem buggy_graph_event?_cases (profile : MachineProfile)
    {id : Nat} {ev : Event SymbolicByte}
    (hev : ((buggyWitness profile).graph (.single (buggyObs profile))).event? id = some ev) :
    (∃ (i : Fin 19), id = i.val ∧ ev = buggyEventAt i) ∨
    (19 ≤ id ∧ id < 87 ∧
      let site := obsSiteAt demoParams (id - 19)
      ev = observerEvent geometry.launch site (resultMemory buggyInitial 1#32 site.physical)) := by
  change (buggyObs profile).events[id]? = some ev at hev
  rw [buggyObs_events_eq, List.getElem?_append, buggyPfxList_length] at hev
  by_cases h1 : id < 19
  · simp only [h1, ↓reduceIte] at hev
    have hget := buggyPfxList_getElem? ⟨id, h1⟩
    rw [hget] at hev
    exact Or.inl ⟨⟨id, h1⟩, rfl, (Option.some.inj hev).symm⟩
  · simp only [h1, ↓reduceIte, List.getElem?_map] at hev
    by_cases h2 : id < 87
    · rw [observationSites_getElem? demoParams (id - 19) (by omega)] at hev
      exact Or.inr ⟨by omega, h2, (Option.some.inj hev).symm⟩
    · have hge : (observationSites demoParams).length ≤ id - 19 := by
        rw [observationSites_length]; omega
      rw [List.getElem?_eq_none hge] at hev
      cases hev

private theorem buggy_plain (profile : MachineProfile) :
    ((buggyWitness profile).graph (.single (buggyObs profile))).PlainEvents := by
  intro id ev hev
  rcases buggy_graph_event?_cases profile hev with ⟨i, _, rfl⟩ | ⟨_, _, rfl⟩
  · fin_cases i <;>
      simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, PlainEvent,
        startEvent, param64Event, param32Event, loadGlobalU32Event,
        storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent,
        weakAttrs, relAttrs, acqAttrs]
  · simp [PlainEvent, observerEvent]

private theorem buggy_no_rmw (profile : MachineProfile) (id : Nat) :
    ¬ ((buggyWitness profile).graph (.single (buggyObs profile))).toByteGraph.rmw id := by
  rintro ⟨op, hop, hrmw⟩
  cases he : ((buggyWitness profile).graph (.single (buggyObs profile))).event? id with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases buggy_graph_event?_cases profile he with ⟨i, _, rfl⟩ | ⟨_, _, rfl⟩
    · fin_cases i <;>
        simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
          param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
          storeGlobalU32Event, exitEvent, Event.memory?] at hm <;>
        (subst hm; simp [MemoryOperation.isRMW] at hrmw)
    · simp [observerEvent, Event.memory?] at hm; subst hm; simp [MemoryOperation.isRMW] at hrmw

private theorem buggy_ownership (profile : MachineProfile) :
    ((buggyWitness profile).graph (.single (buggyObs profile))).eventOwnership := by
  intro id ev hev
  rcases buggy_graph_event?_cases profile hev with ⟨i, _, rfl⟩ | ⟨_, _, rfl⟩
  · fin_cases i <;>
      simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, Event.ownershipOK,
        Event.memory?, EventOrigin.participant, startEvent, param64Event, param32Event,
        loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event, storeGlobalU32Event, exitEvent]
  · simp [Event.ownershipOK, Event.memory?, EventOrigin.participant, observerEvent]

private def buggyInstOf (id : Nat) : Nat :=
  match id with
  | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 14 | 6 => 17 | 7 => 24 | 8 => 27
  | 9 => 0 | 10 => 1 | 11 => 2 | 12 => 3 | 13 => 12 | 14 => 15 | 15 => 18 | 16 => 21 | 17 => 22
  | _ => 0

private theorem buggy_pt_info (profile : MachineProfile) (id : Nat) (pt : ProgramPoint)
    (hp : ((buggyWitness profile).graph (.single (buggyObs profile))).programPoint id = some pt) :
    pt.slot = 0 ∧ pt.phase = 0 ∧
    ((pt.thread = thread tid0 ∧ 1 ≤ id ∧ id ≤ 8 ∧ pt.instruction = buggyInstOf id) ∨
     (pt.thread = thread tid1 ∧ 9 ≤ id ∧ id ≤ 17 ∧ pt.instruction = buggyInstOf id)) := by
  cases he : ((buggyWitness profile).graph (.single (buggyObs profile))).event? id with
  | none => simp [ExecutionGraph.programPoint, he] at hp
  | some ev =>
    have hp' : ev.programPoint = some pt := by simpa [ExecutionGraph.programPoint, he] using hp
    rcases buggy_graph_event?_cases profile he with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
    · fin_cases i <;>
        simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
          param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
          storeGlobalU32Event, exitEvent, Event.programPoint, EventOrigin.programPoint] at hp' <;>
        (subst hp'; first
          | exact ⟨rfl, rfl, Or.inl ⟨rfl, by decide, by decide, rfl⟩⟩
          | exact ⟨rfl, rfl, Or.inr ⟨rfl, by decide, by decide, rfl⟩⟩)
    · simp [observerEvent, Event.programPoint, EventOrigin.programPoint] at hp'

private theorem buggyInstOf_strictMono_prod (a b : Nat) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 8) :
    buggyInstOf a < buggyInstOf b := by
  have h : ∀ x y : Fin 9, 1 ≤ x.val → x.val < y.val → buggyInstOf x.val < buggyInstOf y.val := by decide
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab

private theorem buggyInstOf_strictMono_cons (a b : Nat) (ha : 9 ≤ a) (hab : a < b) (hb : b ≤ 17) :
    buggyInstOf a < buggyInstOf b := by
  have h : ∀ x y : Fin 18, 9 ≤ x.val → x.val < y.val → buggyInstOf x.val < buggyInstOf y.val := by decide
  exact h ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab

private theorem buggy_pp_unique (profile : MachineProfile) :
    ((buggyWitness profile).graph (.single (buggyObs profile))).uniqueProgramPoints := by
  have hne01 : thread tid0 ≠ thread tid1 := fun h => by have := thread_injective h; simp [tid0, tid1] at this
  intro id1 id2 pt hp1 hp2
  obtain ⟨_, _, h1⟩ := buggy_pt_info profile id1 pt hp1
  obtain ⟨_, _, h2⟩ := buggy_pt_info profile id2 pt hp2
  rcases h1 with ⟨ht1, ha1, hb1, hi1⟩ | ⟨ht1, ha1, hb1, hi1⟩ <;>
  rcases h2 with ⟨ht2, ha2, hb2, hi2⟩ | ⟨ht2, ha2, hb2, hi2⟩
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := buggyInstOf_strictMono_prod id1 id2 ha1 hlt hb2; rw [← hi1, ← hi2] at this; omega
    · have := buggyInstOf_strictMono_prod id2 id1 ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega
  · exact False.elim (hne01 (ht1.symm.trans ht2))
  · exact False.elim (hne01 (ht2.symm.trans ht1))
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := buggyInstOf_strictMono_cons id1 id2 ha1 hlt hb2; rw [← hi1, ← hi2] at this; omega
    · have := buggyInstOf_strictMono_cons id2 id1 ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega

private theorem buggy_po_fwd (profile : MachineProfile) (x y : Nat)
    (h : ((buggyWitness profile).graph (.single (buggyObs profile))).po x y) : x < y := by
  have hne01 : thread tid0 ≠ thread tid1 := fun h => by have := thread_injective h; simp [tid0, tid1] at this
  obtain ⟨pt1, pt2, hp1, hp2, hth, hord⟩ := h
  obtain ⟨_, hph1, h1⟩ := buggy_pt_info profile x pt1 hp1
  obtain ⟨_, hph2, h2⟩ := buggy_pt_info profile y pt2 hp2
  have hlt_inst : pt1.instruction < pt2.instruction := by
    rcases hord with hlt | ⟨_, hlt⟩
    · exact hlt
    · omega
  rcases h1 with ⟨ht1, ha1, hb1, hi1⟩ | ⟨ht1, ha1, hb1, hi1⟩ <;>
  rcases h2 with ⟨ht2, ha2, hb2, hi2⟩ | ⟨ht2, ha2, hb2, hi2⟩
  · by_contra hge
    have hle : y ≤ x := by omega
    rcases Nat.lt_or_eq_of_le hle with hgt | rfl
    · have := buggyInstOf_strictMono_prod y x ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega
    · rw [hi1, hi2] at hlt_inst; omega
  · exact False.elim (hne01 (ht1.symm.trans (hth.trans ht2)))
  · exact False.elim (hne01 (ht2.symm.trans (hth.symm.trans ht1)))
  · by_contra hge
    have hle : y ≤ x := by omega
    rcases Nat.lt_or_eq_of_le hle with hgt | rfl
    · have := buggyInstOf_strictMono_cons y x ha2 hgt hb1; rw [← hi1, ← hi2] at this; omega
    · rw [hi1, hi2] at hlt_inst; omega

private theorem buggy_comp_fwd (profile : MachineProfile) (x y : Nat)
    (hc : ((buggyWitness profile).graph (.single (buggyObs profile))).completionSW x y) : x < y := by
  rcases hc with ⟨a, b, _, _, hx, hy, _, hka, _, hkb, _⟩ |
      ⟨a, b, _, _, hx, hy, _, hka, hob, _⟩ |
      ⟨a, b, _, _, hx, hy, _, hka, _, hkb, _⟩ |
      ⟨a, _, _, _, _, _, _, hx, _, hoa, _, _, _⟩
  · have hxb : x < 18 := by
      rcases buggy_graph_event?_cases profile hx with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · fin_cases i <;>
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
            param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
            storeGlobalU32Event, exitEvent] at hka <;> (dsimp only; decide)
      · simp [observerEvent] at hka
    have hyb : y = 18 := by
      rcases buggy_graph_event?_cases profile hy with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · fin_cases i <;>
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
            param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
            storeGlobalU32Event, exitEvent] at hkb
        rfl
      · simp [observerEvent] at hkb
    omega
  · have hxb : x = 18 := by
      rcases buggy_graph_event?_cases profile hx with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · fin_cases i <;>
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
            param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
            storeGlobalU32Event, exitEvent] at hka
        rfl
      · simp [observerEvent] at hka
    have hyb : 19 ≤ y := by
      rcases buggy_graph_event?_cases profile hy with ⟨i, _, rfl⟩ | ⟨hlo, _, rfl⟩
      · fin_cases i <;>
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
            param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
            storeGlobalU32Event, exitEvent] at hob
      · exact hlo
    omega
  · have hxb : x = 0 := by
      rcases buggy_graph_event?_cases profile hx with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · fin_cases i <;>
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
            param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
            storeGlobalU32Event, exitEvent] at hka
        rfl
      · simp [observerEvent] at hka
    have hyb : 1 ≤ y := by
      rcases buggy_graph_event?_cases profile hy with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
      · fin_cases i <;>
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
            param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
            storeGlobalU32Event, exitEvent] at hkb <;> (dsimp only; decide)
      · simp [observerEvent] at hkb
    omega
  · rcases buggy_graph_event?_cases profile hx with ⟨i, _, rfl⟩ | ⟨_, _, rfl⟩
    · fin_cases i <;>
        simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, param64Event,
          param32Event, loadGlobalU32Event, storeSharedU32Event, loadSharedU32Event,
          storeGlobalU32Event, exitEvent] at hoa
    · simp [observerEvent] at hoa

private theorem buggy_unique_write (profile : MachineProfile) (wid : Nat) (byte : PhysicalByte)
    (v : SymbolicByte)
    (hw : ((buggyWitness profile).graph (.single (buggyObs profile))).toByteGraph.writes wid byte v) :
    buggyUniqueWriter byte = some wid := by
  obtain ⟨op, hop, acc, hwr, hph⟩ := hw
  cases he : ((buggyWitness profile).graph (.single (buggyObs profile))).event? wid with
  | none => simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases buggy_graph_event?_cases profile he with ⟨i, rfl, rfl⟩ | ⟨_, _, rfl⟩
    · fin_cases i <;> dsimp only
      all_goals
        try
          simp [buggyEventAt, buggyKernelStartEv, buggyKernelEndEv, startEvent, exitEvent, Event.memory?] at hm
          done
        try
          simp [buggyEventAt, param64Event, param32Event, loadGlobalU32Event,
            loadSharedU32Event, Event.memory?] at hm
          subst hm
          simp at hwr
      · simp [buggyEventAt, storeSharedU32Event, Event.memory?] at hm; subst hm; simp at hwr; subst hwr
        have hph' : (sharedU32Access 0 (by decide) 0#32).atPhysical (memory demoParams).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, _⟩ := hph'
        simp [buggyUniqueWriter, b.isLt]
      · simp [buggyEventAt, storeSharedU32Event, Event.memory?] at hm; subst hm; simp at hwr; subst hwr
        have hph' : (sharedU32Access 64 (by decide) 1#32).atPhysical (memory demoParams).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, _⟩ := hph'
        have hb := b.isLt
        simp [buggyUniqueWriter, show ¬ (64 + b.val < 4) by omega,
          show 64 ≤ 64 + b.val by omega, show 64 + b.val < 68 by omega]
      · simp [buggyEventAt, storeGlobalU32Event, Event.memory?] at hm; subst hm; simp at hwr; subst hwr
        have hph' : (globalU32Access demoParams.outBase (by decide) 1#32).atPhysical
            (memory demoParams).layout byte v := hph
        rw [globalOut_atPhysical_iff demoParams (by decide) (by decide)] at hph'
        obtain ⟨b, rfl, _⟩ := hph'; simp [buggyUniqueWriter, b.isLt]
    · simp [observerEvent, Event.memory?] at hm; subst hm; simp at hwr

private theorem buggy_writer_exists (profile : MachineProfile) (byte : PhysicalByte) (wid : Nat)
    (hu : buggyUniqueWriter byte = some wid) :
    ∃ v, ((buggyWitness profile).graph (.single (buggyObs profile))).toByteGraph.writes wid byte v := by
  rcases byte with ⟨a, o⟩
  unfold buggyUniqueWriter at hu
  dsimp only at hu
  split_ifs at hu with h1 h2 h3
  · injection hu with hw; subst hw
    let b : Fin 4 := ⟨o, h1.2⟩
    have he := buggy_graph_event?_of_fin profile ⟨6, by decide⟩
    refine ⟨integerBytes 4 0#32 b, _,
      by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, buggyEventAt,
        storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (sharedU32Access 0 (by decide) 0#32).atPhysical (memory demoParams).layout ⟨a, o⟩ _
    rw [shared_atPhysical_iff]
    exact ⟨b, by dsimp only [b]; congr 1; exact h1.1; omega, rfl⟩
  · injection hu with hw; subst hw
    let b : Fin 4 := ⟨o - 64, by omega⟩
    have he := buggy_graph_event?_of_fin profile ⟨7, by decide⟩
    refine ⟨integerBytes 4 1#32 b, _,
      by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, buggyEventAt,
        storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (sharedU32Access 64 (by decide) 1#32).atPhysical (memory demoParams).layout ⟨a, o⟩ _
    rw [shared_atPhysical_iff]
    exact ⟨b, by dsimp only [b]; congr 1; exact h2.1; omega, rfl⟩
  · injection hu with hw; subst hw
    let b : Fin 4 := ⟨o, h3.2⟩
    have he := buggy_graph_event?_of_fin profile ⟨16, by decide⟩
    refine ⟨integerBytes 4 (1#32 + 0#32) b, _,
      by simp [ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he, buggyEventAt,
        storeGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
    change (globalU32Access demoParams.outBase (by decide) (1#32 + 0#32)).atPhysical
      (memory demoParams).layout ⟨a, o⟩ _
    rw [globalOut_atPhysical_iff demoParams (by decide) (by decide)]
    exact ⟨b, by dsimp only [b]; congr 1; exact h3.1, rfl⟩

private theorem buggy_read_info (profile : MachineProfile) (rd : Nat) (byte : PhysicalByte)
    (v : SymbolicByte)
    (hr : ((buggyWitness profile).graph (.single (buggyObs profile))).toByteGraph.reads rd byte v) :
    (∀ wid, buggyUniqueWriter byte = some wid → wid < rd) ∧
    ((buggyWitness profile).graph (.single (buggyObs profile))).toByteGraph.sourceValue byte
      (match buggyUniqueWriter byte with | none => .initial | some wid => .event wid) v := by
  let g := (buggyWitness profile).graph (.single (buggyObs profile))
  obtain ⟨op, hop, acc, hrd, hph⟩ := hr
  cases he : g.event? rd with
  | none => simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] at hop
  | some ev =>
    have hm : ev.memory? = some op := by simpa [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, he] using hop
    rcases buggy_graph_event?_cases profile he with ⟨i, rfl, rfl⟩ | ⟨hlo, hhi, rfl⟩
    · fin_cases i
      · simp [buggyEventAt, buggyKernelStartEv, Event.memory?] at hm
      · simp [buggyEventAt, startEvent, Event.memory?] at hm
      · -- 2: pParam0
        simp [buggyEventAt, param64Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param64Access demoParams 0).atPhysical (memory demoParams).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨0, 8 * (0 : Fin 2).val + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨0, _⟩ = _
        simpa [parameterByte, param64Value, b.isLt] using buggy_pre.parameterBytes ⟨b.val, by have := b.isLt; omega⟩
      · -- 3: pParam1
        simp [buggyEventAt, param64Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param64Access demoParams 1).atPhysical (memory demoParams).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨0, 8 * (1 : Fin 2).val + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨0, _⟩ = _
        have h := buggy_pre.parameterBytes ⟨8 + b.val, by have := b.isLt; omega⟩
        simpa [parameterByte, param64Value, show ¬ (8 + b.val < 8) by omega,
          show 8 + b.val < 16 by have := b.isLt; omega] using h
      · -- 4: pParam2
        simp [buggyEventAt, param32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param32Access demoParams).atPhysical (memory demoParams).layout byte v := hph
        rw [param32_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨0, 16 + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨0, _⟩ = _
        have h := buggy_pre.parameterBytes ⟨16 + b.val, by have := b.isLt; omega⟩
        simpa [parameterByte, show ¬ (16 + b.val < 8) by omega, show ¬ (16 + b.val < 16) by omega] using h
      · -- 5: pLoadA 0
        simp [buggyEventAt, loadGlobalU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (globalU32Access (demoParams.aBase + 4 * 0) (by decide) 0#32).atPhysical
            (memory demoParams).layout byte v := hph
        rw [globalA_atPhysical_iff demoParams (by decide) 0 (by decide)] at hph'
        obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨1, 4 * 0 + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨1, _⟩ = _
        simpa [buggyA] using buggy_pre.inputA ⟨0, by decide⟩ b
      · simp [buggyEventAt, storeSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
      · simp [buggyEventAt, storeSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
      · simp [buggyEventAt, exitEvent, Event.memory?] at hm
      · simp [buggyEventAt, startEvent, Event.memory?] at hm
      · -- 10: cParam0
        simp [buggyEventAt, param64Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param64Access demoParams 0).atPhysical (memory demoParams).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨0, 8 * (0 : Fin 2).val + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨0, _⟩ = _
        simpa [parameterByte, param64Value, b.isLt] using buggy_pre.parameterBytes ⟨b.val, by have := b.isLt; omega⟩
      · -- 11: cParam1
        simp [buggyEventAt, param64Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param64Access demoParams 1).atPhysical (memory demoParams).layout byte v := hph
        rw [param64_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨0, 8 * (1 : Fin 2).val + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨0, _⟩ = _
        have h := buggy_pre.parameterBytes ⟨8 + b.val, by have := b.isLt; omega⟩
        simpa [parameterByte, param64Value, show ¬ (8 + b.val < 8) by omega,
          show 8 + b.val < 16 by have := b.isLt; omega] using h
      · -- 12: cParam2
        simp [buggyEventAt, param32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (param32Access demoParams).atPhysical (memory demoParams).layout byte v := hph
        rw [param32_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨0, 16 + b.val⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨0, _⟩ = _
        have h := buggy_pre.parameterBytes ⟨16 + b.val, by have := b.isLt; omega⟩
        simpa [parameterByte, show ¬ (16 + b.val < 8) by omega, show ¬ (16 + b.val < 16) by omega] using h
      · -- 13: cAcq (reads smem[16] written by event 7)
        simp [buggyEventAt, loadSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (sharedU32Access 64 (by decide) 1#32).atPhysical (memory demoParams).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hb := b.isLt
        have hu : buggyUniqueWriter ⟨3, 64 + b.val⟩ = some 7 := by
          simp [buggyUniqueWriter, show ¬ (64 + b.val < 4) by omega,
            show 64 ≤ 64 + b.val by omega, show 64 + b.val < 68 by omega]
        rw [hu]; refine ⟨fun wid h => by cases h; decide, ?_⟩
        change g.toByteGraph.writes 7 ⟨3, 64 + b.val⟩ (integerBytes 4 1#32 b)
        have hw := buggy_graph_event?_of_fin profile ⟨7, by decide⟩
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw,
          buggyEventAt, storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
        change (sharedU32Access 64 (by decide) 1#32).atPhysical (memory demoParams).layout _ _
        rw [shared_atPhysical_iff]; exact ⟨b, rfl, rfl⟩
      · -- 14: cLoadS 0 (reads smem[0] written by event 6)
        simp [buggyEventAt, loadSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (sharedU32Access 0 (by decide) 0#32).atPhysical (memory demoParams).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hu : buggyUniqueWriter ⟨3, 0 + b.val⟩ = some 6 := by
          simp [buggyUniqueWriter, b.isLt]
        rw [hu]; refine ⟨fun wid h => by cases h; decide, ?_⟩
        change g.toByteGraph.writes 6 ⟨3, 0 + b.val⟩ (integerBytes 4 0#32 b)
        have hw := buggy_graph_event?_of_fin profile ⟨6, by decide⟩
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw,
          buggyEventAt, storeSharedU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
        change (sharedU32Access 0 (by decide) 0#32).atPhysical (memory demoParams).layout _ _
        rw [shared_atPhysical_iff]; exact ⟨b, rfl, rfl⟩
      · -- 15: cLoadS 1 (STALE uninitialized smem[1], reads 1#32 from initial memory!)
        simp [buggyEventAt, loadSharedU32Event, Event.memory?] at hm; subst hm; cases hrd
        have hph' : (sharedU32Access 4 (by decide) 1#32).atPhysical (memory demoParams).layout byte v := hph
        rw [shared_atPhysical_iff] at hph'; obtain ⟨b, rfl, rfl⟩ := hph'
        have hb := b.isLt
        have hu : buggyUniqueWriter ⟨3, 4 + b.val⟩ = none := by
          simp [buggyUniqueWriter, show ¬ (4 + b.val < 4) by omega, show ¬ (64 ≤ 4 + b.val) by omega]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        exact buggy_smem1_initial b
      · simp [buggyEventAt, storeGlobalU32Event, Event.memory?] at hm; subst hm; cases hrd
      · simp [buggyEventAt, exitEvent, Event.memory?] at hm
      · simp [buggyEventAt, buggyKernelEndEv, Event.memory?] at hm
    · simp [observerEvent, Event.memory?] at hm; subst hm; cases hrd
      let k := rd - 19
      by_cases h64 : k < 64
      · have hsite : obsSiteAt demoParams k = ⟨⟨.global 0, BitVec.ofNat 64 (demoParams.aBase + k)⟩, ⟨1, k⟩⟩ := by
          simp [obsSiteAt, h64]
        rw [hsite] at hph
        obtain ⟨hsp, hv⟩ := observer_access_physical_unique (memory demoParams).layout
          ⟨⟨.global 0, BitVec.ofNat 64 (demoParams.aBase + k)⟩, ⟨1, k⟩⟩ _ byte v
          (memory_global_a demoParams (by decide) k h64) hph
        subst hsp; subst hv
        have hu : buggyUniqueWriter ⟨1, k⟩ = none := by simp [buggyUniqueWriter]
        rw [hu]; refine ⟨fun _ h => (by cases h), ?_⟩
        change buggyInitial ⟨1, k⟩ = resultMemory buggyInitial 1#32 ⟨1, k⟩
        simp [resultMemory]
      · have hlt4 : k - 64 < 4 := by omega
        have hsite : obsSiteAt demoParams k =
            ⟨⟨.global 0, BitVec.ofNat 64 (demoParams.outBase + (k - 64))⟩, ⟨2, k - 64⟩⟩ := by
          simp [obsSiteAt, h64]
        rw [hsite] at hph
        obtain ⟨hsp, hv⟩ := observer_access_physical_unique (memory demoParams).layout
          ⟨⟨.global 0, BitVec.ofNat 64 (demoParams.outBase + (k - 64))⟩, ⟨2, k - 64⟩⟩ _ byte v
          (memory_global_out demoParams (by decide) (by decide) (k - 64) hlt4) hph
        subst hsp; subst hv
        have hu : buggyUniqueWriter ⟨2, k - 64⟩ = some 16 := by
          simp [buggyUniqueWriter, hlt4]
        rw [hu]; refine ⟨fun wid h => by cases h; omega, ?_⟩
        change g.toByteGraph.writes 16 ⟨2, k - 64⟩ (resultMemory buggyInitial 1#32 ⟨2, k - 64⟩)
        have hw := buggy_graph_event?_of_fin profile ⟨16, by decide⟩
        refine ⟨_, by simp [g, ExecutionGraph.toByteGraph, ExecutionGraph.memory?, hw,
          buggyEventAt, storeGlobalU32Event, Event.memory?]; rfl, _, rfl, ?_⟩
        change (globalU32Access demoParams.outBase (by decide) (1#32 + 0#32)).atPhysical
          (memory demoParams).layout ⟨2, k - 64⟩ _
        rw [globalOut_atPhysical_iff demoParams (by decide) (by decide)]
        refine ⟨⟨k - 64, hlt4⟩, rfl, ?_⟩
        have h10 : (1#32 : Word32) + 0#32 = 1#32 := by decide
        simp [resultMemory, hlt4, h10]

private theorem buggy_candidate_constraints (profile : MachineProfile) :
    CandidateConstraints (.single (buggyObs profile)) (buggyWitness profile) := by
  have hno_sc : ∀ id ev,
      ((buggyWitness profile).graph (.single (buggyObs profile))).event? id = some ev → ¬ ev.scFence := by
    intro id ev hev; have hp := buggy_plain profile id ev hev
    rcases ev with ⟨_, ek⟩; cases ek <;> simp [PlainEvent, Event.scFence] at hp ⊢
  exact build_unique_writer_constraints (buggyObs profile) buggyUniqueWriter (buggyWitness profile)
    (buggyExec_complete profile)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ h => h) rfl
    (buggy_plain profile) hno_sc (buggy_no_rmw profile) (buggy_ownership profile)
    (buggy_pp_unique profile) (buggy_po_fwd profile) (buggy_comp_fwd profile)
    (buggy_unique_write profile) (buggy_writer_exists profile)
    (fun byte wid rd hu ⟨v, hr⟩ => (buggy_read_info profile rd byte v hr).1 wid hu)
    (fun rd byte v hr => (buggy_read_info profile rd byte v hr).2)

/-- Buggy counterexample for `BUG-0018` (pre-PR `#2275`): when `kTiles = 1`, the consumer
omits the `if (k_tile_count == 1)` tail guard and unconditionally reads stale `smem[1] = 1#32`,
producing `out[0] = 1#32 ≠ 0#32 = expectedSum A 1`. -/
theorem buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (A : Fin 16 → Word32) (profile : MachineProfile),
      Pre p initial A ∧
      ∃ e : ObservedExecution (buggyKernel p profile initial),
        Consistent e ∧ e.execution.Complete ∧ ¬ Post p A e.observe := by
  let profile : MachineProfile := { signedDivisionRounding := .towardZero }
  refine ⟨demoParams, buggyInitial, buggyA, profile, buggy_pre,
    buggyObs profile, ⟨buggy_admitted demoParams profile buggyInitial,
      ⟨buggyWitness profile, buggy_candidate_constraints profile⟩⟩,
    buggyExec_complete profile, ?_⟩
  intro hpost
  have h0 := hpost ⟨0, by decide⟩
  have hlay : (memory demoParams).layout ⟨.global 0, BitVec.ofNat 64 (demoParams.outBase + 0)⟩ = some ⟨2, 0⟩ :=
    memory_global_out demoParams (by decide) (by decide) 0 (by decide)
  have hobs := (buggyObs profile).observe_allocated geometry.launch.device
    (BitVec.ofNat 64 (demoParams.outBase + 0)) ⟨2, 0⟩ hlay
  change (buggyObs profile).observe ⟨2, 0⟩ = integerBytes 4 (expectedSum buggyA demoParams.kTiles) ⟨0, by decide⟩ at h0
  rw [hobs] at h0
  change resultMemory buggyInitial 1#32 ⟨2, 0⟩ = integerBytes 4 (expectedSum buggyA demoParams.kTiles) ⟨0, by decide⟩ at h0
  have hexp : expectedSum buggyA demoParams.kTiles = 0#32 := by
    simp [demoParams, expectedSum, buggyA]
  rw [hexp] at h0
  have h0' : integerBytes 4 1#32 ⟨0, by decide⟩ = integerBytes 4 0#32 ⟨0, by decide⟩ := by
    simpa [resultMemory] using h0
  simp [integerBytes, bitBytes] at h0'

end Cutlass.Bug0018PipelineTail
