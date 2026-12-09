import Common.Proof.Relations.CausalityOrderingEvidence
import Kernels.HopperMatmulParam.ComputeCompletionEventsProof
import Common.Proof.Execution.Collectives.AsyncProgramPointRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual following wait_group 0 completes this exact WGMMA issue,
on the one fixed graph/witness. No scheduling or expected-value input is used. -/
theorem compute_required_group_wait_at_source_point (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (start : Nat)
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) (operation : Nat)
    (operationPoint : ProgramPoint) (operationShape : WgmmaN)
    (operationRecord : WgmmaIssueRecord operationShape)
    (emitter : operationPoint.thread=(geometry p).threadId thread)
    (clock : operationPoint.instruction=(descriptorPrefix counter snapshot.waited 5).instruction)
    (operationHere : (w.graph e).wgmmaIssue? operation=some
      (operationPoint,⟨operationShape,operationRecord⟩)) :
    ∃ issue commit wait,
      (w.graph e).wgmmaAsyncIssueOf operation issue ∧
      (w.graph e).event? commit=some (computeCommitEvent p thread snapshot.issued) ∧
      (w.graph e).asyncWait? wait=some
        (⟨(geometry p).threadId thread,snapshot.issued.instruction+1,1,1⟩,⟨.wgmma,0,.full⟩) ∧
      (w.graph e).requiredGroup issue wait := by
  let g:=w.graph e
  obtain ⟨commit,wait,commitHere,waitHere⟩:=
    compute_completion_events p profile initial e w admitted complete thread start counter entry snapshot run pc running
  obtain ⟨issue,async⟩:=constraints.wgmmaGroups.issued operation
    operationPoint operationShape operationRecord operationHere
  have asyncData:=async
  obtain ⟨point,n,record,issuePoint,issueRecord,opHere,issueHere,sameThread,sameInstruction,
    identity,completion⟩:=asyncData
  have pointEq:=congrArg Prod.fst (Option.some.inj (opHere.symm.trans operationHere))
  dsimp only [Prod.fst] at pointEq
  rw [pointEq] at sameThread sameInstruction
  rw [emitter] at sameThread
  rw [clock] at sameInstruction
  let commitPoint : ProgramPoint:=⟨(geometry p).threadId thread,snapshot.issued.instruction,1,1⟩
  let waitPoint : ProgramPoint:=⟨(geometry p).threadId thread,snapshot.issued.instruction+1,1,1⟩
  have commitPointHere : g.programPoint commit=some commitPoint :=
    g.program_point_of_event commit (computeCommitEvent p thread snapshot.issued) commitPoint commitHere rfl
  have waitPointHere : g.programPoint wait=some waitPoint :=
    g.program_point_of_event wait (computeWaitEvent p thread snapshot.issued) waitPoint waitHere rfl
  have committed : g.isCommit commit .wgmma :=
    ⟨computeCommitEvent p thread snapshot.issued,commitPoint,commitHere,rfl,rfl⟩
  have waitRecord : g.asyncWait? wait=some (waitPoint,⟨.wgmma,0,.full⟩) := by
    simp [g,ExecutionGraph.asyncWait?,waitHere,computeWaitEvent,waitPoint]
  have evaluation:=MachineState.evalWgmma_of_data (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) (e.execution.oracle thread) multiplySpec snapshot.data snapshot.valid
  have issuedInstruction:=MachineState.evalWgmma_instruction (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) (e.execution.oracle thread) multiplySpec evaluation
  have issueBeforeCommit : g.po issue commit := by
    apply g.po_of_instruction_lt issue commit issuePoint commitPoint
      (g.async_issue_program_point issue issuePoint issueRecord issueHere) commitPointHere
    · exact sameThread.symm
    · change issuePoint.instruction<snapshot.issued.instruction
      change (descriptorPrefix counter snapshot.waited 5).instruction=issuePoint.instruction at sameInstruction
      omega
  have commitBeforeWait : g.po commit wait :=
    g.po_of_instruction_lt commit wait commitPoint waitPoint commitPointHere waitPointHere rfl (Nat.lt_succ_self _)
  have required : g.requiredGroup issue wait :=
    g.required_group_zero_of_commit issue wait commit issuePoint issueRecord waitPoint ⟨.wgmma,0,.full⟩
      issueHere waitRecord completion rfl committed issueBeforeCommit commitBeforeWait
  exact ⟨issue,commit,wait,async,commitHere,waitRecord,required⟩

#print axioms compute_required_group_wait_at_source_point
end HopperMatmulParam
