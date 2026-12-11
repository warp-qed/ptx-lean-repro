import Kernels.SimpleMegakernel.NativeWitnessAtomicityFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

theorem extended_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) :
    KernelAdmitted (extendedKernel p profile initial larger) := by
  have old := admitted p profile initial
  refine ⟨old.geometry,old.instructions,?_⟩
  change larger.addressing.compatibleWindows
  rw [extension.addressing]
  exact old.addressWindows

section WitnessClosure
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (domain : GlobalObservationDomain larger.layout)
    (extension : Source.NativeMemoryExtends (memory p) larger)
include extension domain
local notation "rwitness" => relationWitness p profile initial pre larger domain
local notation "observation" => witnessObserved p profile initial larger domain
local notation "graph" => witnessGraph p profile initial pre larger domain
theorem witness_memory_axioms :
    (graph).toByteGraph.MemoryAxioms (graph).po ((rwitness).cause (observation)) := by
  intro _
  exact ⟨witness_read_source_law p profile initial pre larger domain extension _ _,witness_value_agreement p profile initial pre larger domain extension _ _,
    witness_coherence_structure p profile initial pre larger domain extension,witness_co_comparability p profile initial pre larger domain extension,
    witness_co_races p profile initial pre larger domain extension _,witness_coherence_axiom p profile initial pre larger domain extension,
    witness_single_copy p profile initial pre larger domain extension,witness_rmw_atomicity p profile initial pre larger domain extension,
    witness_sc_per_location p profile initial pre larger domain extension,witness_read_before_write p profile initial pre larger domain extension,
    witness_write_before_read p profile initial pre larger domain extension⟩


theorem witness_sc_structure : (graph).SCStructure := by
  have plain:=witness_plain_events p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc
  have noSC : ∀ id,¬(graph).isSC id := by
    rintro id ⟨event,he,scope,hkind⟩
    have hp:=plain id event he
    simp [PlainEvent,hkind] at hp
  refine ⟨?_,?_,?_⟩
  · have hempty : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat=>False) x y := by
      intro x y h
      induction h with
      | edge h => cases h
      | tail _ h _ => cases h
    exact fun id h=>hempty id id h
  · intro x y h;cases h
  · intro x y _ hx _ _
    exact False.elim (noSC x hx)

theorem all_candidate_constraints : CandidateConstraints (observation) (rwitness) := by
  have plain:=witness_plain_events p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc
  refine
    { hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph) plain)
      faultFree:=ExecutionCandidate.complete_faultFree _ (witness_execution_complete p profile initial pre larger extension)
      ownership:=witness_ownership p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc
      programPoints:=witness_program_points_unique p profile initial pre larger extension domain (rwitness).rf (rwitness).co (rwitness).sc
      asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph) plain
      asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph) plain
      readsFromEndpoints:=witness_rf_endpoints p profile initial pre larger domain extension
      coherenceEndpoints:=witness_co_endpoints p profile initial pre larger domain extension
      scStructure:=witness_sc_structure p profile initial pre larger domain extension
      proxyFenceForms:=?_
      fullBarrierArrivals:=?_
      fullBarrierReturns:=?_
      barriers:=ExecutionGraph.PlainEvents.barriers (graph) plain geometry (rwitness).barriers
      mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph) plain
      mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((rwitness).base (observation))
      bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph) plain
      copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph) plain
      shuffles:=ExecutionGraph.PlainEvents.shuffles (graph) plain geometry (rwitness).shuffles
      mma:=ExecutionGraph.PlainEvents.mma (graph) plain geometry (rwitness).mma
      ldMatrix:=ExecutionGraph.PlainEvents.ldMatrix (graph) plain geometry (rwitness).ldMatrix
      wgmma:=ExecutionGraph.PlainEvents.wgmma (graph) plain (observation).execution
        (rwitness).wgmma (rwitness).wgmmaControls ((rwitness).cause (observation))
      memory:=witness_memory_axioms p profile initial pre larger domain extension }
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
theorem joint_nonvacuity : ∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete :=
  ⟨observation,⟨extended_admitted p profile initial larger extension,⟨rwitness,all_candidate_constraints p profile initial pre larger domain extension⟩⟩,
    witness_execution_complete p profile initial pre larger extension⟩

include pre in
theorem correctness_and_nonvacuity :
    (∀ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e → e.execution.Complete → Post e.observe) ∧
    (∃ e : ObservedExecution (extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) :=
  ⟨fun e hcons hcomplete=>universal_correctness p profile initial pre larger extension e hcons hcomplete,
    joint_nonvacuity p profile initial pre larger domain extension⟩


end WitnessClosure
#print axioms all_candidate_constraints
#print axioms joint_nonvacuity
#print axioms correctness_and_nonvacuity
end SimpleMegakernel.Unified.NativeFrame
