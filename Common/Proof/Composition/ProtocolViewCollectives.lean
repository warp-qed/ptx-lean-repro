import Common.PTX.MemoryModel.ComponentConsistency
import Common.Proof.Composition.ProtocolViewMemoryRules

namespace PTX.Model.ExecutionGraph

/-- The existing collective checkers use this actual launch's geometry and
execution prefixes. Shared rf/co/sc,all memory events,and the computed shared
cause remain common. This component contains no Post,chosen Oracle,or new
protocol semantics;it is not a complete stream acceptance predicate. -/
structure LaunchProtocolChecks {kernel : KernelLaunch}
    (graph : ExecutionGraph SymbolicByte) (execution : ExecutionCandidate kernel)
    (witness : ConsistencyWitness) : Prop where
  barriers : (graph.forLaunchProtocols kernel.geometry.launch).FullCTABarrierRules
    kernel.geometry witness.barriers
  shuffles : (graph.forLaunchProtocols kernel.geometry.launch).ShuffleRules
    kernel.geometry witness.shuffles
  mma : (graph.forLaunchProtocols kernel.geometry.launch).Mma16816Protocol
    kernel.geometry witness.mma
  ldMatrix : (graph.forLaunchProtocols kernel.geometry.launch).LdMatrixProtocol
    kernel.geometry witness.ldMatrix
  wgmma : (graph.forLaunchProtocols kernel.geometry.launch).WgmmaProtocol
    execution witness.wgmma witness.wgmmaControls
      (graph.wgmmaAwareCause witness.barriers witness.mbarriers)

/-- This check still uses global mixed-size and taint information. Only
collective/control membership is scoped;the caller must assemble shared cause. -/
theorem launch_protocol_checks_iff {kernel : KernelLaunch}
    (graph : ExecutionGraph SymbolicByte) (execution : ExecutionCandidate kernel)
    (witness : ConsistencyWitness)
    (owned : graph.ControlsInLaunch kernel.geometry.launch) :
    graph.LaunchProtocolChecks execution witness ↔
      graph.FullCTABarrierRules kernel.geometry witness.barriers ∧
      graph.ShuffleRules kernel.geometry witness.shuffles ∧
      graph.Mma16816Protocol kernel.geometry witness.mma ∧
      graph.LdMatrixProtocol kernel.geometry witness.ldMatrix ∧
      graph.WgmmaProtocol execution witness.wgmma witness.wgmmaControls
        (graph.wgmmaAwareCause witness.barriers witness.mbarriers) := by
  have same:=graph.forLaunchProtocols_eq_self kernel.geometry.launch owned
  constructor
  · intro checks
    exact ⟨by simpa only [same] using checks.barriers,
      by simpa only [same] using checks.shuffles,
      by simpa only [same] using checks.mma,
      by simpa only [same] using checks.ldMatrix,
      by simpa only [same] using checks.wgmma⟩
  · rintro ⟨barriers,shuffles,mma,ldMatrix,wgmma⟩
    exact ⟨by simpa only [same] using barriers,
      by simpa only [same] using shuffles,
      by simpa only [same] using mma,
      by simpa only [same] using ldMatrix,
      by simpa only [same] using wgmma⟩

#print axioms launch_protocol_checks_iff
end PTX.Model.ExecutionGraph

namespace PTX.Model.CandidateConstraints

/-- Existing certificates supply the SAME five protocol fields when their
actual graph has no foreign nonmemory control events. Proving that provenance
for general interpreted traces is separate from this representation bridge. -/
theorem launch_protocol_checks {kernel : KernelLaunch}
    {observed : ObservedExecution kernel} {witness : ConsistencyWitness}
    (checks : CandidateConstraints observed witness)
    (owned : (witness.graph observed).ControlsInLaunch kernel.geometry.launch) :
    (witness.graph observed).LaunchProtocolChecks observed.execution witness :=
  (ExecutionGraph.launch_protocol_checks_iff _ observed.execution witness owned).mpr
    ⟨checks.barriers,checks.shuffles,checks.mma,checks.ldMatrix,checks.wgmma⟩

#print axioms launch_protocol_checks
end PTX.Model.CandidateConstraints
