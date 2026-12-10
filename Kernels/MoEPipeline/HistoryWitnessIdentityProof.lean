import Kernels.MoEPipeline.HistoryWitnessProtocolsProof
import Common.Proof.Composition.SequentialProgramIdentityRules

namespace MoEPipeline.HistoryWitness
open PTX.Model
variable {cfg : Config} {profile : MachineProfile} {initial final : InitialMemory}
set_option autoImplicit false

theorem program_points (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) : (graph trace).uniqueProgramPoints := by
  have launches : (trace.snapshots.map (·.launch)).Nodup := by
    rw [trace.snapshots_launches]
    exact (actual_sequential_plan cfg profile valid).control_plan.1
  exact historyMemoryPlan.graph_points_of_local_evidence trace
    (witness trace).rf (witness trace).co (witness trace).sc launches evidence owners

theorem actual_single_writer (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ x y byte vx vy,(baseGraph trace).toByteGraph.writes x byte vx →
      (baseGraph trace).toByteGraph.writes y byte vy → x=y ∧ vx=vy :=
  single_writer valid trace complete (program_points valid trace evidence owners)

#print axioms program_points
#print axioms actual_single_writer
end MoEPipeline.HistoryWitness
