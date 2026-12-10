import Kernels.MoEPipeline.HistoryCombineProducerProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false

/-- Recover the actual source launch and candidate at this fixed MoE
stage index. No consistency or mathematical input specification is used. -/
theorem actual_history_routing_snapshot (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    ∃ localInitial,∃ e : ObservedExecution (MoERouting.kernel (routingParams cfg) profile localInitial),
      trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile localInitial,e⟩ := by
  have length : trace.snapshots.length=3 := by
    have same:=congrArg List.length trace.snapshots_launches
    simpa [stages] using same
  have bounded : 0<trace.snapshots.length := by omega
  let snapshot:=trace.snapshots[0]'bounded
  have found : trace.snapshots[0]?=some snapshot:=List.getElem?_eq_getElem bounded
  obtain ⟨sourceStage,stageFound,incoming,observed,snapshotSame⟩:=
    trace.snapshot_at_stage 0 snapshot found
  simp only [stages,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
  subst sourceStage
  refine ⟨(routing cfg profile).input incoming,observed,?_⟩
  exact found.trans (congrArg some snapshotSame)

#print axioms actual_history_routing_snapshot
/-- Recover the actual source launch and candidate at this fixed MoE
stage index. No consistency or mathematical input specification is used. -/
theorem actual_history_experts_snapshot (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    ∃ localInitial,∃ e : ObservedExecution (MoEExperts.kernel (expertParams cfg) profile localInitial),
      trace.snapshots[1]?=some ⟨MoEExperts.kernel (expertParams cfg) profile localInitial,e⟩ := by
  have length : trace.snapshots.length=3 := by
    have same:=congrArg List.length trace.snapshots_launches
    simpa [stages] using same
  have bounded : 1<trace.snapshots.length := by omega
  let snapshot:=trace.snapshots[1]'bounded
  have found : trace.snapshots[1]?=some snapshot:=List.getElem?_eq_getElem bounded
  obtain ⟨sourceStage,stageFound,incoming,observed,snapshotSame⟩:=
    trace.snapshot_at_stage 1 snapshot found
  simp only [stages,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
  subst sourceStage
  refine ⟨(experts cfg profile).input incoming,observed,?_⟩
  exact found.trans (congrArg some snapshotSame)

#print axioms actual_history_experts_snapshot
/-- Recover the actual source launch and candidate at this fixed MoE
stage index. No consistency or mathematical input specification is used. -/
theorem actual_history_combine_snapshot (cfg : Config) (profile : MachineProfile)
    (trace : SequentialTrace (stages cfg profile) initial final) :
    ∃ localInitial,∃ e : ObservedExecution (MoECombine.kernel (combineParams cfg) profile localInitial),
      trace.snapshots[2]?=some ⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩ := by
  have length : trace.snapshots.length=3 := by
    have same:=congrArg List.length trace.snapshots_launches
    simpa [stages] using same
  have bounded : 2<trace.snapshots.length := by omega
  let snapshot:=trace.snapshots[2]'bounded
  have found : trace.snapshots[2]?=some snapshot:=List.getElem?_eq_getElem bounded
  obtain ⟨sourceStage,stageFound,incoming,observed,snapshotSame⟩:=
    trace.snapshot_at_stage 2 snapshot found
  simp only [stages,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at stageFound
  subst sourceStage
  refine ⟨(combine cfg profile).input incoming,observed,?_⟩
  exact found.trans (congrArg some snapshotSame)

#print axioms actual_history_combine_snapshot
end MoEPipeline
