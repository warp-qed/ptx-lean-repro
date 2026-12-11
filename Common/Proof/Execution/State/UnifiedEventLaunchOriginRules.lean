import Common.Proof.Execution.State.TensorMapReplaceEventRules
import Common.Proof.Execution.State.CvtaParamRules
import Common.Proof.Execution.Memory.MemoryEventLaunchOriginRules
import Common.Proof.Execution.State.ControlEventLaunchOriginRules
import Common.Proof.Execution.Collectives.CollectiveEventLaunchOriginRules

namespace PTX.Model.MachineState
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Every opcode of the current common interpreter preserves actual source
launches. Faulting/unsupported branches cannot fabricate successful events. -/
theorem evalOpcode_preserves_events_in_launch (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (opcode : Opcode)
    (success : s.evalOpcode geometry thread profile environment oracle opcode=.ok next)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch next.events := by
  cases opcode with
  | scalar spec=>exact evalScalar_events_in_launch s next geometry thread profile oracle spec success prior
  | cvtaParam spec=>
    exact events_in_launch_of_equal _ _ _ (evalCvtaParam_control_frame s next geometry thread environment spec success).2.2.2.2 prior
  | addressConversion spec=>
    exact events_in_launch_of_equal _ _ _ (evalAddressConversion_control_frame s next geometry thread environment spec success).2.2.2.2 prior
  | realConversion spec=>
    exact events_in_launch_of_equal _ _ _ (evalRealConversion_control_frame s next geometry thread spec success).2.2.2.2 prior
  | load spec=>exact evalLoad_events_in_launch s next geometry thread environment oracle spec success prior
  | store spec=>exact evalStore_events_in_launch s next geometry thread environment spec success prior
  | vectorLoad spec=>exact evalVectorLoad_events_in_launch s next geometry thread environment oracle spec success prior
  | vectorStore spec=>exact evalVectorStore_events_in_launch s next geometry thread environment oracle spec success prior
  | registerMemory spec=>exact evalRegisterMemory_events_in_launch s next geometry thread environment oracle spec success prior
  | atomic spec=>exact evalAtomic_events_in_launch s next geometry thread environment oracle spec success prior
  | shuffle spec=>exact evalShuffle_events_in_launch s next geometry thread oracle spec success prior
  | mbarrier spec=>exact evalMBarrier_events_in_launch s next geometry thread environment oracle spec success prior
  | cpAsync spec=>exact evalCpAsync_events_in_launch s next geometry thread environment oracle spec success prior
  | bulkCopy spec=>exact evalBulkCopy_events_in_launch s next geometry thread environment oracle spec success prior
  | copyMBarrier spec=>exact evalCopyMBarrier_events_in_launch s next geometry thread environment spec success prior
  | tensorMapReplace spec=>exact evalTensorMapReplace_events_in_launch s next geometry thread environment oracle spec success prior
  | tma2D spec=>exact evalTma2D_events_in_launch s next geometry thread environment oracle spec success prior
  | wgmma spec=>exact evalWgmma_events_in_launch s next geometry thread environment oracle spec success prior
  | mma16816 spec=>exact evalMma16816_events_in_launch s next geometry thread oracle spec success prior
  | ldMatrix spec=>exact evalLdMatrix_events_in_launch s next geometry thread environment oracle spec success prior
  | proxyFence spec=>exact evalProxyFence_events_in_launch s next geometry thread environment spec success prior
  | barrier spec=>exact evalBarrier_events_in_launch s next geometry thread spec success prior
  | wgmmaFence | copyWaitAll | fence _ _ | aliasFence=>
    cases success
    exact emitKinds_events_in_launch s geometry thread _ prior
  | asyncCommit family=>
    cases family <;> cases success
    all_goals exact emitKinds_events_in_launch s geometry thread _ prior
  | asyncWait wait=>
    simp only [evalOpcode] at success
    split at success
    · cases success
    · split at success
      all_goals cases success
      all_goals exact emitKinds_events_in_launch s geometry thread _ prior

theorem step_preserves_events_in_launch
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (instruction : Instruction)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch
      (s.step geometry thread profile environment oracle instruction).events := by
  rcases instruction with ⟨guard,opcode⟩
  cases status : s.status with
  | exited | fault fault=>simpa only [step,status] using prior
  | running=>
    cases guard with
    | none=>
      cases executed : s.evalOpcode geometry thread profile environment oracle opcode with
      | error fault=>simpa only [step,status,executed] using prior
      | ok next=>
        simpa only [step,status,executed] using
          evalOpcode_preserves_events_in_launch s next geometry thread profile environment oracle opcode executed prior
    | some predicate=>
      cases condition : s.predicate predicate with
      | error fault=>simpa only [step,status,condition] using prior
      | ok take=>
        cases take with
        | false=>simpa only [step,status,condition,advance] using prior
        | true=>
          cases executed : s.evalOpcode geometry thread profile environment oracle opcode with
          | error fault=>simpa only [step,status,condition,executed] using prior
          | ok next=>
            simpa only [step,status,condition,executed] using
              evalOpcode_preserves_events_in_launch s next geometry thread profile environment oracle opcode executed prior

theorem tick_preserves_events_in_launch
    (program : List Instruction) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (prior : EventsInLaunch geometry.launch s.events) :
    EventsInLaunch geometry.launch
      (tick program geometry thread profile environment oracle s).events := by
  cases status : s.status with
  | exited | fault fault=>simpa only [tick,status] using prior
  | running=>
    cases fetched : program[s.pc]? with
    | none=>simpa only [tick,status,fetched] using prior
    | some instruction=>
      simpa only [tick,status,fetched] using
        step_preserves_events_in_launch s geometry thread profile environment oracle instruction prior

/-- Actual finite execution provenance,including false guards,faulted prefixes
and every current opcode. No Pre,Consistent,Complete or Oracle hypothesis. -/
theorem run_events_in_launch
    (program : List Instruction) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (steps : Nat) :
    EventsInLaunch geometry.launch
      (run program geometry thread profile environment oracle steps).events := by
  induction steps with
  | zero=>exact program_singleton_in_launch geometry thread 0 0 0 _
  | succ steps previous=>
    exact tick_preserves_events_in_launch program _ geometry thread profile environment oracle previous


#print axioms evalOpcode_preserves_events_in_launch
#print axioms run_events_in_launch
end PTX.Model.MachineState
