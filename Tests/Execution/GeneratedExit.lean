import Common.PTX.MemoryModel.ComponentConsistency

namespace PTX.Tests.GeneratedExit
open PTX.Model

def noMemory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun _ => none,fun _ => none⟩

def kernel (geometry : LaunchGeometry) (profile : MachineProfile) (initial : InitialMemory) :
    KernelLaunch :=
  ⟨[⟨none,.scalar .exit⟩],geometry,profile,noMemory,initial⟩

def execution (geometry : LaunchGeometry) (profile : MachineProfile) (initial : InitialMemory) :
    ExecutionCandidate (kernel geometry profile initial) :=
  ⟨fun _ _ => .scalar (.bits 32 0),fun _ => 1⟩

def domain (geometry : LaunchGeometry) (profile : MachineProfile) (initial : InitialMemory) :
    GlobalObservationDomain (kernel geometry profile initial).memory.layout :=
  { sites := []
    global := by simp
    resolved := by simp
    unique := by simp
    covers := by intros _ _ _ h; cases h }

def observed (geometry : LaunchGeometry) (profile : MachineProfile) (initial : InitialMemory) :
    ObservedExecution (kernel geometry profile initial) :=
  ⟨execution geometry profile initial,domain geometry profile initial,initial⟩

def witness : ConsistencyWitness :=
  { rf := fun _ _ _ => False
    co := fun _ _ _ => False
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := ⟨fun _ => [],fun _ _ => MBarrierLife.initial,fun _ => 0⟩
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

noncomputable def graph (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) : ExecutionGraph SymbolicByte :=
  witness.graph (observed geometry profile initial)

def threadEvents (thread : ThreadId) : List (Event SymbolicByte) :=
  [⟨.program ⟨thread,0,0,0⟩,.threadStart⟩,⟨.program ⟨thread,1,0,0⟩,.threadExit⟩]

theorem complete (geometry : LaunchGeometry) (profile : MachineProfile) (initial : InitialMemory) :
    (execution geometry profile initial).Complete := by
  intro thread
  rfl

theorem actual_thread_events (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (thread : ThreadCoord geometry) :
    (execution geometry profile initial).threadEvents thread =
      threadEvents (geometry.threadId thread) := rfl

theorem actual_graph_events (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).events =
      [⟨.boundary geometry.launch,.boundary .kernelStart⟩] ++
      geometry.threads.flatMap threadEvents ++
      [⟨.boundary geometry.launch,.boundary .kernelEnd⟩] := by
  simp only [graph,ConsistencyWitness.graph,ObservedExecution.toGraph,
    ObservedExecution.events,ObservedExecution.observerEvents,observed,domain,execution,
    ExecutionCandidate.events,LaunchGeometry.threads,List.flatMap_map]
  simp only [List.map_nil,List.append_nil]
  rfl

def points (geometry : LaunchGeometry) : List ProgramPoint :=
  (geometry.threads.product [0,1]).map fun p => ⟨p.1,p.2,0,0⟩

theorem points_nodup (geometry : LaunchGeometry) : (points geometry).Nodup := by
  have hp : (geometry.threads.product [0,1]).Nodup :=
    geometry.threads_nodup.product (by decide)
  apply hp.map
  intro a b h
  rcases a with ⟨aThread,ai⟩
  rcases b with ⟨bt,bi⟩
  simp only [ProgramPoint.mk.injEq] at h
  rcases h with ⟨rfl,rfl,_⟩
  rfl

theorem actual_program_points (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    ((graph geometry profile initial).events.filterMap Event.programPoint) = points geometry := by
  rw [actual_graph_events]
  simp [points,threadEvents,Event.programPoint,EventOrigin.programPoint,
    List.product,List.filterMap_cons,List.filterMap_nil,List.filterMap_append,List.filterMap_flatMap,List.map_flatMap]

theorem program_point_identity (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).uniqueProgramPoints := by
  apply ExecutionGraph.uniqueProgramPoints_of_filterMap_nodup
  rw [actual_program_points]
  exact points_nodup geometry


theorem actual_event_shape (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) (event : Event SymbolicByte)
    (h : (graph geometry profile initial).event? id = some event) :
    event = ⟨.boundary geometry.launch,.boundary .kernelStart⟩ ∨
    event = ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ ∨
    ∃ thread, thread ∈ geometry.threads ∧
      (event = ⟨.program ⟨thread,0,0,0⟩,.threadStart⟩ ∨
       event = ⟨.program ⟨thread,1,0,0⟩,.threadExit⟩) := by
  have hm := List.mem_of_getElem? h
  rw [actual_graph_events] at hm
  simp only [List.mem_append,List.mem_flatMap,
    threadEvents,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with (hstart | ⟨thread,ht,hkind⟩) | hend
  · exact Or.inl hstart
  · exact Or.inr (Or.inr ⟨thread,ht,hkind⟩)
  · exact Or.inr (Or.inl hend)

theorem no_async_origin (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) (event : Event SymbolicByte)
    (h : (graph geometry profile initial).event? id = some event) :
    event.origin.asyncIdentity? = none := by
  rcases actual_event_shape geometry profile initial id event h with
    rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;> rfl

theorem ownership (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).eventOwnership := by
  intro id event h
  rcases actual_event_shape geometry profile initial id event h with
    rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
    intro operation hmemory <;> cases hmemory

theorem no_memory (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).memory? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.memory?,Event.memory?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.memory?,Event.memory?,he]


theorem no_placement_read (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).placementRead? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.placementRead?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.placementRead?,he]

theorem no_proxy_fence (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).proxyFence? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.proxyFence?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.proxyFence?,he]


theorem no_async_issue (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).asyncIssue? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.asyncIssue?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.asyncIssue?,he]


theorem no_mbarrier (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).mbarrier? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.mbarrier?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.mbarrier?,he]


theorem no_barrier_arrival (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).barrierArrival? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.barrierArrival?,Event.barrierArrival?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.barrierArrival?,Event.barrierArrival?,he]


theorem no_barrier_return (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).barrierReturn? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.barrierReturn?,Event.barrierReturn?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.barrierReturn?,Event.barrierReturn?,he]


theorem no_shuffle (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).shuffle? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.shuffle?,Event.shuffle?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.shuffle?,Event.shuffle?,he]


theorem no_mma (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).mma16816? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.mma16816?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.mma16816?,he]


theorem no_ldmatrix (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).ldMatrix? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.ldMatrix?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.ldMatrix?,he]


theorem no_wgmma (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).wgmmaIssue? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.wgmmaIssue?,he]


theorem no_wgmma_control (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    (graph geometry profile initial).wgmmaControl? id = none := by
  cases he : (graph geometry profile initial).event? id with
  | none => simp [ExecutionGraph.wgmmaControl?,he]
  | some event =>
      rcases actual_event_shape geometry profile initial id event he with
        rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;>
        simp [ExecutionGraph.wgmmaControl?,he]


theorem async_identity_rules (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).AsyncIdentityRules := by
  constructor
  · intros
    simp_all [no_async_issue geometry profile initial]
  · intros
    simp_all [no_async_issue geometry profile initial]
  · intro id event identity he hid
    rw [no_async_origin geometry profile initial id event he] at hid
    cases hid

theorem async_slots (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).uniqueAsyncOrigins := by
  intro x y first last thread instruction agent slot hx hy hfirst hlast
  have hn := no_async_origin geometry profile initial x first hx
  simp [hfirst,EventOrigin.asyncIdentity?] at hn

theorem no_sc (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    ¬ (graph geometry profile initial).isSC id := by
  rintro ⟨event,he,scope,hkind⟩
  rcases actual_event_shape geometry profile initial id event he with
    rfl | rfl | ⟨thread,_,rfl | rfl⟩ <;> cases hkind

theorem sc_structure (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).SCStructure := by
  refine ⟨?_,?_,?_⟩
  · intro id h
    have hf := Rel.tc_of_transitive
      (r := (graph geometry profile initial).sc) (fun {_ _ _} h _ => False.elim h) h
    exact hf
  · intro x y h
    cases h
  · intro x y _ hx _
    exact False.elim (no_sc geometry profile initial x hx)

theorem barrier_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).FullCTABarrierRules geometry witness.barriers := by
  constructor <;> intros <;>
    simp_all [ExecutionGraph.PairedBarrierReturns,no_barrier_arrival geometry profile initial,no_barrier_return geometry profile initial]

theorem mbarrier_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).MBarrierProtocol witness.mbarriers := by
  constructor <;> intros <;>
    simp_all [ExecutionGraph.mbarrierPosition,witness,no_mbarrier geometry profile initial]

theorem mbarrier_serialization (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    ExecutionGraph.mbarrierCausalityCompatible witness.mbarriers
      (witness.base (observed geometry profile initial)) := by
  unfold ExecutionGraph.mbarrierCausalityCompatible
  intros
  simp_all [ExecutionGraph.mbarrierPosition,witness]

theorem bulk_completion_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).BulkCompletionProtocol := by
  constructor
  · intros
    simp_all [no_async_issue geometry profile initial]
  · intros
    simp_all [ExecutionGraph.bulkCompleteTxOf,no_async_issue geometry profile initial]
  · intro id event record count he horigin hkind hop
    simp [no_async_origin geometry profile initial id event he] at horigin

theorem copy_mbarrier_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).CopyMBarrierProtocol witness.mbarriers := by
  constructor
  · intros
    simp_all [no_async_issue geometry profile initial]
  · intros
    simp_all [ExecutionGraph.copyMBarrierArrivalOf,no_async_issue geometry profile initial]
  · intros
    simp_all [no_async_issue geometry profile initial]
  · intros
    simp_all [ExecutionGraph.copyMBarrierReserveOf,no_async_issue geometry profile initial]
  · intros
    simp_all [ExecutionGraph.copyMBarrierReserveOf,no_async_issue geometry profile initial]
  · intro id event control count drop tx noComplete token he horigin hkind hop
    simp [no_async_origin geometry profile initial id event he] at horigin
  · intros
    simp_all [no_mbarrier geometry profile initial]

theorem shuffle_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).ShuffleRules geometry witness.shuffles := by
  constructor <;> intros <;> simp_all [no_shuffle geometry profile initial]

theorem mma_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).Mma16816Protocol geometry witness.mma := by
  constructor <;> intros <;> simp_all [no_mma geometry profile initial]

theorem ldmatrix_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).LdMatrixProtocol geometry witness.ldMatrix := by
  constructor <;> intros <;> simp_all [no_ldmatrix geometry profile initial]

theorem wgmma_protocol (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).WgmmaProtocol
      (execution geometry profile initial) witness.wgmma witness.wgmmaControls
        (witness.cause (observed geometry profile initial)) := by
  constructor
  · constructor <;> intros <;> simp_all [no_wgmma geometry profile initial]
  · constructor <;> intros <;> simp_all [no_wgmma_control geometry profile initial]
  · simp [ExecutionGraph.WgmmaResultRule,no_wgmma geometry profile initial]


theorem no_reads (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    ¬ (graph geometry profile initial).toByteGraph.reads id byte value := by
  rintro ⟨operation,hmemory,_⟩
  change (graph geometry profile initial).memory? id = some operation at hmemory
  rw [no_memory geometry profile initial id] at hmemory
  cases hmemory

theorem no_writes (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    ¬ (graph geometry profile initial).toByteGraph.writes id byte value := by
  rintro ⟨operation,hmemory,_⟩
  change (graph geometry profile initial).memory? id = some operation at hmemory
  rw [no_memory geometry profile initial id] at hmemory
  cases hmemory

theorem no_strong_pair (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (x y : Nat) :
    ¬ (graph geometry profile initial).toByteGraph.strong
      (graph geometry profile initial).po x y := by
  rintro ⟨first,last,hfirst,_⟩
  change (graph geometry profile initial).memory? x = some first at hfirst
  rw [no_memory geometry profile initial x] at hfirst
  cases hfirst

theorem no_rmw (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) (id : Nat) :
    ¬ (graph geometry profile initial).toByteGraph.rmw id := by
  rintro ⟨operation,hmemory,_⟩
  change (graph geometry profile initial).memory? id = some operation at hmemory
  rw [no_memory geometry profile initial id] at hmemory
  cases hmemory

theorem memory_laws (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    (graph geometry profile initial).toByteGraph.MemoryAxioms
      (graph geometry profile initial).po
      (witness.cause (observed geometry profile initial)) := by
  intro _
  constructor
  · intro id byte ⟨value,hread⟩ _
    exact False.elim (no_reads geometry profile initial id byte value hread)
  · intro id byte source value hread _ _
    exact False.elim (no_reads geometry profile initial id byte value hread)
  · refine ⟨?_,?_,?_,?_⟩
    · intro byte source h
      cases h
    · intro byte source middle target h _
      cases h
    · intro byte source target h
      cases h
    · intro byte id value hwrite
      exact False.elim (no_writes geometry profile initial id byte value hwrite)
  · intro byte x y vx vy _ hx _ _
    exact False.elim (no_writes geometry profile initial x byte vx hx)
  · intro byte x y _
    exact ⟨fun h => h,fun h => h⟩
  · intro x y byte value other hx _ _
    exact False.elim (no_writes geometry profile initial x byte value hx)
  · intro read write _ _ _ hstrong
    exact False.elim (no_strong_pair geometry profile initial read write hstrong)
  · intro atomic _ _ _ _ hrmw
    exact False.elim (no_rmw geometry profile initial atomic hrmw)
  · intro slice _ id hpath
    apply (graph geometry profile initial).po_acyclic id
    apply Rel.tc_mono (p := hpath)
    intro x y hedge
    rcases hedge.2.1 with hpo | hcomm
    · exact hpo
    · exact False.elim (no_strong_pair geometry profile initial x y hcomm.1)
  · intro read write byte ⟨value,hread⟩
    exact False.elim (no_reads geometry profile initial read byte value hread)
  · intro write read byte source value hwrite
    exact False.elim (no_writes geometry profile initial write byte value hwrite)

theorem all_candidate_constraints (geometry : LaunchGeometry) (profile : MachineProfile)
    (initial : InitialMemory) :
    CandidateConstraints (observed geometry profile initial) witness := by
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (no_placement_read geometry profile initial)
      faultFree := ExecutionCandidate.complete_faultFree _ (complete geometry profile initial)
      ownership := ownership geometry profile initial
      programPoints := program_point_identity geometry profile initial
      asyncIdentities := async_identity_rules geometry profile initial
      asyncSlots := async_slots geometry profile initial
      readsFromEndpoints := ?_
      coherenceEndpoints := ?_
      scStructure := sc_structure geometry profile initial
      proxyFenceForms := ?_
      fullBarrierArrivals := ?_
      fullBarrierReturns := ?_
      barriers := barrier_protocol geometry profile initial
      mbarriers := mbarrier_protocol geometry profile initial
      mbarrierSerialization := mbarrier_serialization geometry profile initial
      bulkCompletion := bulk_completion_protocol geometry profile initial
      copyMBarrierCompletion := copy_mbarrier_protocol geometry profile initial
      shuffles := shuffle_protocol geometry profile initial
      mma := mma_protocol geometry profile initial
      ldMatrix := ldmatrix_protocol geometry profile initial
      wgmma := wgmma_protocol geometry profile initial
      memory := memory_laws geometry profile initial }
  · intro byte source read h
    cases h
  · intro byte source target h
    cases h
  · intro id point fence h
    have hn := no_proxy_fence geometry profile initial id
    change (graph geometry profile initial).proxyFence? id = some (point,fence) at h
    rw [hn] at h
    cases h
  · intro id point use h
    have hn := no_barrier_arrival geometry profile initial id
    change (graph geometry profile initial).barrierArrival? id = some (point,use) at h
    rw [hn] at h
    cases h
  · intro id point use h
    have hn := no_barrier_return geometry profile initial id
    change (graph geometry profile initial).barrierReturn? id = some (point,use) at h
    rw [hn] at h
    cases h

/-- Actual interpreter-generated finite execution and one common relation/
matching witness for every geometry, profile and total initial byte map.
This is an assembly smoke test, not paper Consistent or a kernel migration. -/
theorem generated_complete_component_execution (geometry : LaunchGeometry)
    (profile : MachineProfile) (initial : InitialMemory) :
    ∃ e : ObservedExecution (kernel geometry profile initial),
      e.execution.Complete ∧ ComponentConsistent e :=
  ⟨observed geometry profile initial,complete geometry profile initial,
    witness,all_candidate_constraints geometry profile initial⟩

theorem generated_observation_preserves_initial (geometry : LaunchGeometry)
    (profile : MachineProfile) (initial : InitialMemory) :
    (observed geometry profile initial).observe = initial := by
  funext byte
  simp [ObservedExecution.observe,observed,domain,kernel]

end PTX.Tests.GeneratedExit
