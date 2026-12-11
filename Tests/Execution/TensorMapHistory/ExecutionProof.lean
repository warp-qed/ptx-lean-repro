import Tests.Execution.TensorMapHistory.SourceProof
import Tests.Execution.TensorMapHistory.ProducerProof
import Tests.Execution.TensorMapHistory.ConsumerFinishProof
namespace PTX.Model.Tests.TensorMapHistory

noncomputable def producerRun (profile : MachineProfile) (oracle : Oracle) : MachineState :=
  MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) oracle 5
noncomputable def consumerRun (profile : MachineProfile) (map : TensorMap2D)
    (first second : BitVec 64) : MachineState :=
  MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
    (consumerOracle map first second) 12

/-- A fixed host parameter read consumes no ordinary-memory query. -/
theorem producer_parameters_direct (profile : MachineProfile) (oracle : Oracle) :
    (MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) oracle 2).query=0 := by
  rw [producer_run_parameters]
  rfl

theorem producer_actual_exit (profile : MachineProfile) :
    (producerRun profile (producerOracle oldMap)).status=.exited :=
  producer_reaches_exit profile oldMap

theorem consumer_run_copied (profile : MachineProfile) (first second : BitVec 64) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (consumerOracle newMap first second) 6=consumerCopied first second := by
  rw [MachineState.run,consumer_run_before_tma]
  change (match consumerArrived.evalTma2D (geometry 1) (coord 1) (memory 1)
    (consumerOracle newMap first second) tmaSpec with
    | .ok next=>next | .error fault=>{consumerArrived with status:=.fault fault})=_
  rw [actual_consumer_tma]

theorem consumer_run_waited (profile : MachineProfile) (first second : BitVec 64) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (consumerOracle newMap first second) 7=consumerWaited first second := by
  rw [MachineState.run,consumer_run_copied]
  change (match (consumerCopied first second).evalMBarrier (geometry 1) (coord 1) (memory 1)
    (consumerOracle newMap first second) barrierWait with
    | .ok next=>next | .error fault=>{consumerCopied first second with status:=.fault fault})=_
  rw [actual_consumer_wait]

theorem consumer_run_branched (profile : MachineProfile) (first second : BitVec 64) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (consumerOracle newMap first second) 8=consumerBranched first second := by
  rw [MachineState.run,consumer_run_waited]
  rfl

theorem consumer_run_first (profile : MachineProfile) (first second : BitVec 64) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (consumerOracle newMap first second) 9=consumerFirst first second := by
  rw [MachineState.run,consumer_run_branched]
  change (match (consumerBranched first second).evalLoad (geometry 1) (coord 1) (memory 1)
    (consumerOracle newMap first second) (sharedLoad ⟨0,by decide⟩ 1) with
    | .ok next=>next | .error fault=>{consumerBranched first second with status:=.fault fault})=_
  rw [actual_shared_load (consumerBranched first second) ⟨0,by decide⟩ 1 first
    (consumerOracle newMap first second) (by rfl)]
  rfl

theorem consumer_run_second (profile : MachineProfile) (first second : BitVec 64) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (consumerOracle newMap first second) 10=consumerSecond first second := by
  rw [MachineState.run,consumer_run_first]
  change (match (consumerFirst first second).evalLoad (geometry 1) (coord 1) (memory 1)
    (consumerOracle newMap first second) (sharedLoad ⟨1,by decide⟩ 2) with
    | .ok next=>next | .error fault=>{consumerFirst first second with status:=.fault fault})=_
  rw [actual_shared_load (consumerFirst first second) ⟨1,by decide⟩ 2 second
    (consumerOracle newMap first second) (by rfl)]
  rfl

theorem consumer_run_invalidated (profile : MachineProfile) (first second : BitVec 64) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (consumerOracle newMap first second) 11=consumerInvalidated first second := by
  rw [MachineState.run,consumer_run_second]
  change (match (consumerSecond first second).evalMBarrier (geometry 1) (coord 1) (memory 1)
    (consumerOracle newMap first second) barrierInval with
    | .ok next=>next | .error fault=>{consumerSecond first second with status:=.fault fault})=_
  rw [actual_consumer_invalidate]

theorem consumer_actual_exit (profile : MachineProfile) (first second : BitVec 64) :
    (consumerRun profile newMap first second).status=.exited := by
  unfold consumerRun
  rw [MachineState.run,consumer_run_invalidated]
  rfl

theorem consumer_actual_values (profile : MachineProfile) (first second : BitVec 64) :
    (consumerRun profile newMap first second).registers 1=some (.bits 64 first) ∧
      (consumerRun profile newMap first second).registers 2=some (.bits 64 second) := by
  unfold consumerRun
  rw [MachineState.run,consumer_run_invalidated]
  change (consumerInvalidated first second).registers 1=_ ∧
    (consumerInvalidated first second).registers 2=_
  simp [consumerInvalidated,consumerSecond,consumerFirst,sharedResult,MachineState.advance,
    MachineState.write,MachineState.emitMemory,put]

theorem consumer_actual_queries (profile : MachineProfile) (first second : BitVec 64) :
    (consumerRun profile newMap first second).query=6 := by
  unfold consumerRun
  rw [MachineState.run,consumer_run_invalidated]
  rfl

#print axioms producer_parameters_direct
#print axioms producer_actual_exit
#print axioms consumer_actual_exit
#print axioms consumer_actual_values
#print axioms consumer_actual_queries
end PTX.Model.Tests.TensorMapHistory
