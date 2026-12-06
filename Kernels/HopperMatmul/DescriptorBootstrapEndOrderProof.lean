import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapReadCompletionProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The source ret really occurs after the second wait's clock49. The proof
uses the actual output snapshot and running/exit bounds,not a chosen clock. -/
theorem ReadLoopEvidence.later_exit_in_graph {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ exit clock,49<clock ∧ (w.graph e).event? exit=some
      ⟨.program ⟨(geometry params).threadId (coord params 8),clock,0,0⟩,.threadExit⟩:=by
  let thread:=coord params 8
  obtain ⟨raw,rawExists⟩:=complete_raw_execution params profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (loop.complete thread)
  have addressFrame:=output_frame (threadWord params thread) raw.entry.output raw.loopFinal 9 (by decide)
  have writeFrame:=raw.output.trace.frame
  have writtenRunning : raw.output.written.status=.running:=
    writeFrame.2.1.trans (addressFrame.2.1.trans raw.loopRunning)
  let writtenIndex:=prefillSteps params thread+6+raw.loopCount+13
  have writtenClock:=MachineState.run_instruction_of_running program (geometry params) thread profile
    (memory params) (e.execution.oracle thread) admitted.instructions writtenIndex (by
      change (runState params profile thread (e.execution.oracle thread) writtenIndex).status=.running
      rw [raw.outputWrittenRun]
      exact writtenRunning)
  change (runState params profile thread (e.execution.oracle thread) writtenIndex).instruction=writtenIndex+1 at writtenClock
  rw [raw.outputWrittenRun] at writtenClock
  have stageFrame:=stage_frame 1 loop.first.final 8 (by decide)
  have waitControl:=loop.second.computed.trace.control (by rw [stageFrame.1,loop.firstPC])
  have waitedRunning : loop.second.computed.waited.status=.running:=
    waitControl.2.trans (stageFrame.2.1.trans loop.firstRunning)
  have beforeExit:=MachineState.running_index_before_exit program (geometry params) thread profile
    (memory params) (e.execution.oracle thread) (prefillSteps params thread+6+raw.loopCount+14)
    (40+8+loop.second.computed.polls) (by
      change (runState params profile thread (e.execution.oracle thread) _).status=.exited
      rw [raw.outputExitRun]
      rfl) (by
      change (runState params profile thread (e.execution.oracle thread) _).status=.running
      rw [loop.second.computeRun.waitedRun]
      exact waitedRunning)
  rw [loop.poll_counts.2] at beforeExit
  have later : 49<raw.output.written.instruction:=by
    rw [writtenClock]
    dsimp only [writtenIndex]
    omega
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry params).threadId thread,raw.output.written.instruction,0,0⟩,.threadExit⟩
  have member : event∈e.execution.threadEvents thread:=by
    change event∈(runState params profile thread (e.execution.oracle thread) (e.execution.steps thread)).events
    rw [raw.completedRun]
    simp [OutputSnapshot.final,exitState,event]
  have rawMember : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,member⟩
  have observed : event∈e.events:=by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ rawMember))
  obtain ⟨exit,here⟩:=List.mem_iff_getElem?.mp observed
  exact ⟨exit,raw.output.written.instruction,later,here⟩

/-- This actual stage1 wait reaches every matching launch-end event through
the real ret and the original API completion edge. -/
theorem ReadLoopEvidence.second_wait_before_end {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (admitted : KernelAdmitted (kernel params profile initial))
    (second : Nat) (secondHere : (w.graph e).event? second=some (successfulAcquireEvent params (coord params 8) 1 49))
    (finish : Nat) (boundary : Event SymbolicByte) (launch : LaunchId)
    (endHere : (w.graph e).event? finish=some boundary) (endOrigin : boundary.origin=.boundary launch)
    (endKind : boundary.kind=.boundary .kernelEnd)
    (sameLaunch : ((geometry params).threadId (coord params 8)).launch=launch) :
    (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers second finish:=by
  obtain ⟨exit,clock,later,exitHere⟩:=loop.later_exit_in_graph w admitted
  have secondPoint:=(w.graph e).program_point_of_event second _
    ⟨(geometry params).threadId (coord params 8),49,0,0⟩ secondHere rfl
  have exitPoint:=(w.graph e).program_point_of_event exit _
    ⟨(geometry params).threadId (coord params 8),clock,0,0⟩ exitHere rfl
  have before : (w.graph e).po second exit:=
    (w.graph e).po_of_instruction_lt second exit _ _ secondPoint exitPoint rfl later
  have api : (w.graph e).completionSW exit finish:=
    Or.inl ⟨_,boundary,⟨(geometry params).threadId (coord params 8),clock,0,0⟩,launch,
      exitHere,endHere,rfl,rfl,endOrigin,endKind,sameLaunch⟩
  apply Rel.tc_trans ((w.graph e).po_into_wgmma_base w.barriers w.mbarriers before)
  exact (w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
    ((w.graph e).ordinary_base_subset_copy_aware_base w.barriers w.mbarriers
      ((w.graph e).sw_into_ordinary_base w.barriers (Or.inr (Or.inr (Or.inr api)))))

/-- A return from kernelEnd to this first input would form a base cycle
through the REAL later mbarrier wait,violating its original serialization.
No global acyclicity axiom or terminal-observer assumption is introduced. -/
theorem FirstReadCompletion.no_base_from_end {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    {loop : ReadLoopEvidence e.execution} (read : FirstReadCompletion e w loop)
    (constraints : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel params profile initial))
    (finish : Nat) (boundary : Event SymbolicByte) (launch : LaunchId)
    (endHere : (w.graph e).event? finish=some boundary) (endOrigin : boundary.origin=.boundary launch)
    (endKind : boundary.kind=.boundary .kernelEnd)
    (sameLaunch : ((geometry params).threadId (coord params 8)).launch=launch) :
    ¬(w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers finish read.id:=by
  intro back
  obtain ⟨second,secondHere,secondRecord⟩:=loop.second_wait_in_graph w admitted
  obtain ⟨object,index,resolved,position⟩:=constraints.mbarriers.covers second
    (successfulAcquireRecord params (coord params 8) 1) secondRecord
  have toEnd:=loop.second_wait_before_end w admitted second secondHere finish boundary launch endHere endOrigin endKind sameLaunch
  have toSecond:=read.base_before_second_wait second secondHere
  have cycle:=Rel.tc_trans toEnd (Rel.tc_trans back toSecond)
  have impossible:=constraints.mbarrierSerialization object index index second second position position cycle
  exact (Nat.lt_irrefl index) impossible

#print axioms ReadLoopEvidence.later_exit_in_graph
#print axioms ReadLoopEvidence.second_wait_before_end
#print axioms FirstReadCompletion.no_base_from_end
end HopperMatmul.DescriptorBootstrap
