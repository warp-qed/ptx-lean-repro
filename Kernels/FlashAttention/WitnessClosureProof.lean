import Kernels.FlashAttention.WitnessPositionProof
namespace FlashAttention.Witness
open PTX.Model
noncomputable def relationWitness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) : ConsistencyWitness :=
  { rf:=witnessRF p profile initial q k v alpha pre
    co:=witnessCO p profile initial q k v alpha pre
    sc:=fun _ _=>False
    barriers:=⟨fun _=>0⟩
    mbarriers:=ExecutionGraph.emptyMBarrierMatching
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=⟨fun _=>0⟩
    wgmmaControls:=⟨fun _=>0⟩ }

noncomputable def witnessGraph (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) :
    ExecutionGraph SymbolicByte :=
  (relationWitness p profile initial q k v alpha pre).graph
    (observed p profile initial q k v alpha pre)

section WitnessMemory
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
local notation "rwitness" => relationWitness p profile initial q k v alpha pre
local notation "observation" => observed p profile initial q k v alpha pre
local notation "graph" => witnessGraph p profile initial q k v alpha pre
local notation "baseGraph" => ObservedExecution.toGraph (observed p profile initial q k v alpha pre)
  (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)


theorem witness_reads_same_endpoints (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph).toByteGraph.reads id byte value ↔ (baseGraph).toByteGraph.reads id byte value := Iff.rfl
theorem witness_writes_same_endpoints (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (graph).toByteGraph.writes id byte value ↔ (baseGraph).toByteGraph.writes id byte value := Iff.rfl

theorem witness_plain_events : (graph).PlainEvents :=
  fun id event he=>(observed_event_basic p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).1
theorem witness_ownership : (graph).eventOwnership :=
  fun id event he=>(observed_event_basic p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).2.1
theorem witness_no_release (id : Nat) (event : Event SymbolicByte) (he : (graph).event? id=some event) :
    event.hasRelease=false :=
  (observed_event_basic p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc id event he).2.2

theorem witness_rf_event_forward (byte : PhysicalByte) (write read : Nat)
    (h : (graph).rf byte (.event write) read) : write<read := by
  have hs : WriteSource.event write=selectedSource p profile initial q k v alpha pre byte:=h.1
  have hexists:=selected_source_exists p profile initial q k v alpha pre byte
  rw [←hs] at hexists
  obtain ⟨written,hwrite⟩:=hexists
  obtain ⟨thread,hr,hc,j,hevent,hbyte,hvalue⟩:=graph_write_cases p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc write byte written hwrite
  have hb : byte.allocation=3:=congrArg PhysicalByte.allocation hbyte
  obtain ⟨value,hread⟩:=h.2
  obtain ⟨site,hsite,hobserver⟩:=read_is_observer p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc read byte value hread hb
  have hwpos:=program_position p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc write _ hevent
    ⟨(geometry p).threadId thread,Outer.loopTime p p.n.toNat+4,0,0⟩ rfl
  have hrpos:=observer_position p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc read _ hobserver
    (geometry p).launch site.address rfl
  omega

theorem witness_from_read_empty (byte : PhysicalByte) (read write : Nat)
    (h : (graph).toByteGraph.fr byte read write) : False := by
  obtain ⟨source,hrf,hco⟩:=h
  obtain ⟨hsource,id,value,htarget,hwrite⟩:=hco
  subst source
  have hs:=selected_source_of_write p profile initial q k v alpha pre id byte value hwrite
  have he : WriteSource.initial=.event id:=hrf.1.trans hs
  cases he

theorem witness_single_copy : (graph).toByteGraph.SingleCopyAtomicity (graph).po := by
  rintro read write byte other source _ _ ⟨value,hw⟩ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write p profile initial q k v alpha pre actual other written hwrite
  have he : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases he

theorem witness_rmw_atomicity : (graph).toByteGraph.RMWAtomicity (graph).po := by
  intro atom write byte other source _ _ _ _ hco
  cases hco.1

theorem witness_co_comparability : (graph).toByteGraph.CoherenceComparability (graph).po := by
  intro byte x y vx vy hne hx hy _
  exact False.elim (hne (writes_unique p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1)

theorem witness_co_races (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.CoherenceRaceFreedom (graph).po cause := by
  intro byte x y _
  constructor <;> intro h <;> cases h.1

theorem witness_communication_forward (x y : Nat) (h : (graph).toByteGraph.communication x y) : x<y := by
  obtain ⟨byte,h⟩:=h
  rcases h with hr | hc | hf
  · exact witness_rf_event_forward p profile initial q k v alpha pre byte x y hr
  · cases hc.1
  · exact False.elim (witness_from_read_empty p profile initial q k v alpha pre byte x y hf.2)

theorem witness_sc_per_location : (graph).toByteGraph.SCPerLocation (graph).po := by
  intro slice _ id hpath
  apply Nat.lt_irrefl id
  apply Rel.tc_of_transitive (r:=fun x y : Nat=>x<y) (fun {_ _ _} h k=>Nat.lt_trans h k)
  apply Rel.tc_mono (s:=fun x y : Nat=>x<y) _ hpath
  rintro x y ⟨_,h,_⟩
  rcases h with hpo | ⟨_,hc⟩
  · exact po_forward p profile initial q k v alpha pre
      (rwitness).rf (rwitness).co (rwitness).sc x y hpo
  · exact witness_communication_forward p profile initial q k v alpha pre x y hc

theorem witness_cause_forward (byte : PhysicalByte) (x y : Nat)
    (h : (graph).wgmmaAwareCause (rwitness).barriers (rwitness).mbarriers byte x y) : x<y := by
  exact ExecutionGraph.PlainEvents.cause_forward (graph)
    (witness_plain_events p profile initial q k v alpha pre)
    (witness_no_release p profile initial q k v alpha pre)
    (fun _ _ h=>h)
    (po_forward p profile initial q k v alpha pre (rwitness).rf (rwitness).co (rwitness).sc)
    (completion_forward p profile initial q k v alpha pre (rwitness).rf (rwitness).co (rwitness).sc)
    (witness_rf_event_forward p profile initial q k v alpha pre)
    (rwitness).barriers (rwitness).mbarriers byte x y h

theorem witness_coherence_axiom : (graph).toByteGraph.CoherenceAxiom ((rwitness).cause (observation)) := by
  intro x y byte vx vy hx hy hc
  have heq:=(writes_unique p profile initial q k v alpha pre
    (rwitness).rf (rwitness).co (rwitness).sc x y byte vx vy hx hy).1
  have hlt:=witness_cause_forward p profile initial q k v alpha pre byte x y hc
  omega

theorem witness_read_before_write : (graph).toByteGraph.CausalityReadBeforeWrite ((rwitness).cause (observation)) := by
  intro read write byte _ _ hc hrf
  have hf:=witness_cause_forward p profile initial q k v alpha pre byte read write hc
  have hb:=witness_rf_event_forward p profile initial q k v alpha pre byte write read hrf
  omega

theorem witness_write_before_read : (graph).toByteGraph.CausalityWriteBeforeRead ((rwitness).cause (observation)) := by
  rintro write read byte source value hw _ _ ⟨rfl,actual,written,heq,hwrite⟩ hrf
  have hs:=selected_source_of_write p profile initial q k v alpha pre actual byte written hwrite
  have he : WriteSource.initial=.event actual:=hrf.1.trans hs
  cases he

theorem witness_memory_axioms : (graph).toByteGraph.MemoryAxioms (graph).po ((rwitness).cause (observation)) := by
  intro _
  exact ⟨witness_read_source_law p profile initial q k v alpha pre _ _,
    witness_value_agreement p profile initial q k v alpha pre _ _,
    witness_coherence_structure p profile initial q k v alpha pre,
    witness_co_comparability p profile initial q k v alpha pre,
    witness_co_races p profile initial q k v alpha pre _,
    witness_coherence_axiom p profile initial q k v alpha pre,
    witness_single_copy p profile initial q k v alpha pre,
    witness_rmw_atomicity p profile initial q k v alpha pre,
    witness_sc_per_location p profile initial q k v alpha pre,
    witness_read_before_write p profile initial q k v alpha pre,
    witness_write_before_read p profile initial q k v alpha pre⟩

#print axioms witness_rf_event_forward
#print axioms witness_cause_forward
#print axioms witness_memory_axioms
end WitnessMemory


section WitnessClosure
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
local notation "rwitness" => relationWitness p profile initial q k v alpha pre
local notation "observation" => observed p profile initial q k v alpha pre
local notation "graph" => witnessGraph p profile initial q k v alpha pre

theorem witness_sc_structure : (graph).SCStructure := by
  have plain:=witness_plain_events p profile initial q k v alpha pre
  have noSC : ∀ id,¬(graph).isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have hempty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h=>cases h
      | tail _ h _=>cases h
    exact fun id h=>hempty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem all_candidate_constraints : CandidateConstraints (observation) (rwitness) := by
  have plain:=witness_plain_events p profile initial q k v alpha pre
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _
        (execution_complete p profile initial q k v alpha pre)
      ownership:=witness_ownership p profile initial q k v alpha pre
      programPoints:=program_points_unique p profile initial q k v alpha pre
        (rwitness).rf (rwitness).co (rwitness).sc
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph) plain
      readsFromEndpoints:=witness_rf_endpoints p profile initial q k v alpha pre
      coherenceEndpoints:=witness_co_endpoints p profile initial q k v alpha pre
      scStructure:=witness_sc_structure p profile initial q k v alpha pre
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (graph) plain (geometry p) (rwitness).barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((rwitness).base (observation))
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (graph) plain (geometry p) (rwitness).shuffles
      mma:=ExecutionGraph.PlainEvents.mma (graph) plain (geometry p) (rwitness).mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (graph) plain (geometry p) (rwitness).ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (graph) plain (observation).execution
        (rwitness).wgmma (rwitness).wgmmaControls ((rwitness).cause (observation))
      memory:=witness_memory_axioms p profile initial q k v alpha pre }
  · intro id point fence h
    change (graph).proxyFence? id=some (point,fence) at h
    rw [ExecutionGraph.PlainEvents.no_proxyFence (graph) plain] at h
    cases h
  · intro id point use h
    change (graph).barrierArrival? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierArrival (graph) plain] at h
    cases h
  · intro id point use h
    change (graph).barrierReturn? id=some (point,use) at h
    rw [ExecutionGraph.PlainEvents.no_barrierReturn (graph) plain] at h
    cases h

include pre in
theorem joint_nonvacuity :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨observation,
    ⟨kernel_admitted p profile initial q k v alpha pre,
      ⟨rwitness,all_candidate_constraints p profile initial q k v alpha pre⟩⟩,
    execution_complete p profile initial q k v alpha pre⟩


end WitnessClosure
#print axioms joint_nonvacuity
end FlashAttention.Witness

namespace FlashAttention
open PTX.Model
theorem joint_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  Witness.joint_nonvacuity p profile initial q k v alpha pre

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) :
    (∀ e : ObservedExecution (kernel p profile initial),Consistent e → e.execution.Complete →
      Post p q k v alpha e.observe) ∧
    (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e consistent complete=>universal_correctness p profile initial q k v alpha pre e consistent complete,
    joint_nonvacuity p profile initial q k v alpha pre⟩

#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end FlashAttention
