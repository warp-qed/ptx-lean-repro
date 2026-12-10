import Kernels.MoEPipeline.HistoryWitnessRelationsProof
import Common.Proof.Composition.SequentialSnapshotEvidenceRules
import Common.Proof.Composition.SequentialPlainProtocolRules

namespace MoEPipeline.HistoryWitness
open PTX.Model
variable {cfg : Config} {profile : MachineProfile} {initial final : InitialMemory}
set_option autoImplicit false

/-- Every original field is assembled on THIS witness and actual shared
graph. The canonical snapshot facts justify the plain protocol records;
program-point identity and actual memory laws remain explicit proof duties.
No local Consistent predicate is used as a shared consistency rule. -/
theorem constraints_of_memory_and_points (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (points : (graph trace).uniqueProgramPoints)
    (memory : (graph trace).toByteGraph.MemoryAxioms (graph trace).po
      ((witness trace).cause (.stream trace historyMemoryPlan))) :
    CandidateConstraints (.stream trace historyMemoryPlan) (witness trace) := by
  have plain : (graph trace).PlainEvents:=historyMemoryPlan.graph_plain_of_local_evidence
    trace (witness trace).rf (witness trace).co (witness trace).sc evidence
  have ownership : (graph trace).eventOwnership:=historyMemoryPlan.graph_ownership_of_local_evidence
    trace (witness trace).rf (witness trace).co (witness trace).sc evidence
  have views : ∀ snapshot∈trace.snapshots,(graph trace |>.forLaunchProtocols snapshot.launch).PlainEvents := by
    intro snapshot member
    exact ExecutionGraph.plain_for_launch_protocols (graph trace) plain snapshot.launch
  refine
    {hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead (graph trace) plain)
     faultFree:=?_
     ownership:=ownership
     programPoints:=points
     asyncIdentities:=ExecutionGraph.PlainEvents.async_identities (graph trace) plain
     asyncSlots:=ExecutionGraph.PlainEvents.async_origins_unique (graph trace) plain
     readsFromEndpoints:=rf_endpoints trace
     coherenceEndpoints:=co_endpoints trace
     scStructure:=sc_structure trace plain
     proxyFenceForms:=?_
     fullBarrierArrivals:=?_
     fullBarrierReturns:=?_
     barriers:=?_
     mbarriers:=ExecutionGraph.PlainEvents.mbarriers (graph trace) plain
     mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization ((witness trace).base (.stream trace historyMemoryPlan))
     bulkCompletion:=ExecutionGraph.PlainEvents.bulk_completion (graph trace) plain
     copyMBarrierCompletion:=ExecutionGraph.PlainEvents.copy_mbarrier_completion (graph trace) plain
     shuffles:=?_
     mma:=?_
     ldMatrix:=?_
     wgmma:=?_
     memory:=memory}
  · intro snapshot member
    exact ExecutionCandidate.complete_faultFree snapshot.observed.execution
      (trace.snapshot_complete snapshot member complete)
  · intro id point fence found
    change (graph trace).proxyFence? id=some (point,fence) at found
    rw [ExecutionGraph.PlainEvents.no_proxyFence (graph trace) plain] at found
    cases found
  · intro id point use found
    change (graph trace).barrierArrival? id=some (point,use) at found
    rw [ExecutionGraph.PlainEvents.no_barrierArrival (graph trace) plain] at found
    cases found
  · intro id point use found
    change (graph trace).barrierReturn? id=some (point,use) at found
    rw [ExecutionGraph.PlainEvents.no_barrierReturn (graph trace) plain] at found
    cases found
  · intro snapshot member
    exact ExecutionGraph.PlainEvents.barriers _ (views snapshot member) snapshot.kernel.geometry (witness trace).barriers
  · intro snapshot member
    exact ExecutionGraph.PlainEvents.shuffles _ (views snapshot member) snapshot.kernel.geometry (witness trace).shuffles
  · intro snapshot member
    exact ExecutionGraph.PlainEvents.mma _ (views snapshot member) snapshot.kernel.geometry (witness trace).mma
  · intro snapshot member
    exact ExecutionGraph.PlainEvents.ldMatrix _ (views snapshot member) snapshot.kernel.geometry (witness trace).ldMatrix
  · intro snapshot member
    exact ExecutionGraph.PlainEvents.wgmma _ (views snapshot member) snapshot.observed.execution
      (witness trace).wgmma (witness trace).wgmmaControls ((witness trace).cause (.stream trace historyMemoryPlan))

#print axioms constraints_of_memory_and_points
end MoEPipeline.HistoryWitness
