import Tests.Execution.TensorMapHistory.TensorMapInputSourceProof
import Common.Proof.Composition.SequentialTensorMapSourceRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_stream_control_plan (profile : MachineProfile) :
    StreamControlPlan [producerStage profile,consumerStage profile] := by
  refine ⟨?_,?_,?_⟩
  · change ([⟨0,0⟩,⟨0,1⟩] : List LaunchId).Nodup
    decide
  · intro stage member
    exact stage.represented_tensor_maps_supported
  · intro first memberFirst second memberSecond
    simp only [List.mem_cons,List.not_mem_nil,or_false] at memberFirst memberSecond
    rcases memberFirst with rfl | rfl <;> rcases memberSecond with rfl | rfl <;> rfl

theorem actual_context_admitted (profile : MachineProfile) (first second : BitVec 64) :
    (ExecutionContext.stream (history profile first second) memoryPlan).Admitted :=
  ⟨actual_stream_control_plan profile,actual_snapshots_admitted profile first second,
    actual_source_admitted profile first second,actual_terminal_aligned profile first second⟩

/-- Complete consistency on the same history and witness. The general
source capability has been proved universally from the original interpreter;
all22 fields,resource/input admission and actual Complete remain explicit. -/
theorem actual_consistent (profile : MachineProfile) (first second : BitVec 64) :
    Consistent (.stream (history profile first second) memoryPlan) :=
  ⟨actual_context_admitted profile first second,history_component_consistent profile first second⟩

theorem actual_joint_nonvacuity (profile : MachineProfile) (first second : BitVec 64) :
    ∃ e : ExecutionContext,e=.stream (history profile first second) memoryPlan ∧
      Consistent e ∧ e.Complete :=
  ⟨.stream (history profile first second) memoryPlan,rfl,
    actual_consistent profile first second,history_complete profile first second⟩

#print axioms actual_context_admitted
#print axioms actual_consistent
#print axioms actual_joint_nonvacuity
end PTX.Model.Tests.TensorMapHistory
