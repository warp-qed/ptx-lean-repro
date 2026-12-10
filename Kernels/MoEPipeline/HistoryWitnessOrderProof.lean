import Kernels.MoEPipeline.HistoryWitnessIdentityProof
import Common.Proof.Composition.SequentialCutOrderRules
import Common.Proof.Relations.PlainSynchronizationOrderRules

namespace MoEPipeline.HistoryWitness
open PTX.Model
variable {cfg : Config} {profile : MachineProfile} {initial final : InitialMemory}
set_option autoImplicit false

theorem po_forward (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ x y,(graph trace).po x y → x<y := by
  have launches : (trace.snapshots.map (·.launch)).Nodup := by
    rw [trace.snapshots_launches]
    exact (actual_sequential_plan cfg profile valid).control_plan.1
  exact historyMemoryPlan.graph_po_forward trace
    (witness trace).rf (witness trace).co (witness trace).sc launches evidence owners

theorem completion_forward (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ x y,(graph trace).completionSW x y → x<y := by
  have launches : (trace.snapshots.map (·.launch)).Nodup := by
    rw [trace.snapshots_launches]
    exact (actual_sequential_plan cfg profile valid).control_plan.1
  exact historyMemoryPlan.graph_completion_forward trace
    (witness trace).rf (witness trace).co (witness trace).sc launches evidence owners

theorem base_forward (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ x y,(witness trace).base (.stream trace historyMemoryPlan) x y → x<y := by
  have plain : (graph trace).PlainEvents:=historyMemoryPlan.graph_plain_of_local_evidence trace
    (witness trace).rf (witness trace).co (witness trace).sc evidence
  have noRelease:=historyMemoryPlan.graph_no_release_of_local_evidence trace
    (witness trace).rf (witness trace).co (witness trace).sc evidence
  have noSC : ∀ x y,¬(graph trace).sc x y:=fun _ _ empty=>empty
  have ordinary:=ExecutionGraph.PlainEvents.base_forward (graph trace) plain noRelease noSC
    (po_forward valid trace evidence owners) (completion_forward valid trace evidence owners)
    (witness trace).barriers (witness trace).mbarriers
  intro x y path
  change Rel.TC (Rel.union ((graph trace).wgmmaAwareBaseCausality
    (witness trace).barriers (witness trace).mbarriers)
    (Rel.union trace.apiSW trace.outputCutSW)) x y at path
  have step : ∀ x y,Rel.union ((graph trace).wgmmaAwareBaseCausality
      (witness trace).barriers (witness trace).mbarriers)
      (Rel.union trace.apiSW trace.outputCutSW) x y → x<y := by
    intro x y edge
    rcases edge with old | api | cut
    · exact ordinary x y old
    · exact trace.api_forward x y api
    · exact trace.output_cut_forward x y cut
  induction path with
  | edge edge=>exact step _ _ edge
  | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)

theorem cause_forward (valid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ byte x y,(witness trace).cause (.stream trace historyMemoryPlan) byte x y → x<y := by
  have plain : (graph trace).PlainEvents:=historyMemoryPlan.graph_plain_of_local_evidence trace
    (witness trace).rf (witness trace).co (witness trace).sc evidence
  have completion:=completion_forward valid trace evidence owners
  have synchronized : ∀ x y,(witness trace).synchronization (.stream trace historyMemoryPlan) x y → x<y := by
    intro x y edge
    rcases edge with localEdge | cut
    · exact completion x y localEdge
    · exact trace.output_cut_forward x y cut
  exact ExecutionGraph.PlainEvents.cause_sync_forward (graph trace) plain (witness trace).mbarriers
    ((witness trace).base (.stream trace historyMemoryPlan))
    ((witness trace).synchronization (.stream trace historyMemoryPlan))
    (base_forward valid trace evidence owners) completion synchronized
    (ForwardSingleWriter.rf_forward (baseGraph trace).toByteGraph)

#print axioms po_forward
#print axioms completion_forward
#print axioms base_forward
#print axioms cause_forward
end MoEPipeline.HistoryWitness
