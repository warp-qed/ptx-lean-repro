import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapReadClockProof
import Kernels.HopperMatmul.ComputeRequiredWaitProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- The actual first B input,its own collective issue,and its required group
wait,all in one fixed observer graph. This record is proof evidence only. -/
structure FirstReadCompletion {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) where
  id : Nat
  access : MemoryAccess SymbolicByte
  space : access.footprint.space=.shared ((geometry params).threadId (coord params 8)).cta
  base : access.footprint.base=4098
  size : access.footprint.size=2
  here : (w.graph e).event? id=some
    (MachineState.wgmmaReadEvent ((geometry params).threadId (coord params 8)) 31 8 access)
  operation : Nat
  issue : Nat
  wait : Nat
  readOf : (w.graph e).wgmmaReadOf operation id
  owned : (w.graph e).asyncEffectOf issue id
  waitHere : (w.graph e).asyncWait? wait=some
    (⟨(geometry params).threadId (coord params 8),33,1,1⟩,⟨.wgmma,0,.full⟩)
  completed : (w.graph e).groupCompletionOrder id wait

theorem ReadLoopEvidence.first_read_completion {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (constraints : CausalityOrderingEvidence e w)
    (admitted : KernelAdmitted (kernel params profile initial)) :
    Nonempty (FirstReadCompletion e w loop):=by
  let thread:=coord params 8
  let snapshot:=loop.first.computed
  let state:=descriptorPrefix (0:BitVec 32) snapshot.waited 5
  let g:=w.graph e
  have clocks:=loop.compute_clocks admitted
  obtain ⟨access,space,base,size,member⟩:=first_compute_B_read (e.execution.oracle thread) loop.entry snapshot
  change MachineState.wgmmaReadEvent ((geometry params).threadId thread) state.instruction 8 access∈snapshot.issued.events at member
  have inputClock : state.instruction=31:=clocks.1
  have issuedClock : snapshot.issued.instruction=32:=clocks.2.1
  rw [inputClock] at member
  have inputControl:=snapshot.input_control loop.entryPC
  have dataFrame:=multiply_data_frame params thread state snapshot.data
  have issuedRunning : snapshot.issued.status=.running:=by
    rw [snapshot.valid.nextState,dataFrame.2.1]
    exact inputControl.2.trans loop.entryRunning
  have beforeExit:=MachineState.running_index_before_exit program (geometry params) thread profile (memory params)
    (e.execution.oracle thread) (e.execution.steps thread) (15+8+snapshot.polls+5+1)
    (loop.complete thread) (by
      change (runState params profile thread (e.execution.oracle thread) (15+8+snapshot.polls+5+1)).status=.running
      rw [loop.first.computeRun.issuedRun]
      exact issuedRunning)
  obtain ⟨id,found⟩:=observed_event_of_prefix e admitted thread (15+8+snapshot.polls+5+1)
    (by omega) snapshot.issued loop.first.computeRun.issuedRun
    (MachineState.wgmmaReadEvent ((geometry params).threadId thread) 31 8 access) member
  have here : g.event? id=some (MachineState.wgmmaReadEvent ((geometry params).threadId thread) 31 8 access):=
    found w.rf w.co w.sc
  obtain ⟨operation,operationHere⟩:=MachineState.completed_run_wgmma_record_event e admitted loop.complete thread
    (15+8+snapshot.polls+5) state snapshot.issued multiplySpec snapshot.data loop.first.computeRun.inputRun
    (inputControl.2.trans loop.entryRunning)
    (by change program[(descriptorPrefix (0:BitVec 32) snapshot.waited 5).pc]?=some ⟨none,.wgmma multiplySpec⟩
        rw [inputControl.1];exact multiply_source) snapshot.valid w.rf w.co w.sc
  change g.wgmmaIssue? operation=some
    (⟨(geometry params).threadId thread,state.instruction,0,0⟩,
      ⟨multiplySpec.n,snapshot.data.record state⟩) at operationHere
  obtain ⟨issue,commit,wait,async,commitHere,waitHere,required⟩:=compute_required_group_wait params profile initial e w
    constraints admitted loop.complete thread 15 0 loop.entry snapshot loop.first.computeRun loop.entryPC loop.entryRunning
    operation operationHere
  obtain ⟨point,n,record,issuePoint,issueRecord,opHere,issueHere,sameThread,sameInstruction,identity,completion⟩:=async
  have pointEq:=congrArg Prod.fst (Option.some.inj (opHere.symm.trans operationHere))
  dsimp only [Prod.fst] at pointEq
  have owned : g.asyncEffectOf issue id:=by
    refine ⟨issuePoint,issueRecord,_,issueHere,here,?_⟩
    change some ⟨(geometry params).threadId thread,31,0⟩=some issueRecord.identity
    rw [identity,pointEq,inputClock]
  let memory : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((geometry params).threadId thread),.load,⟨.weak,none,.async⟩,some access,none⟩
  have memoryHere : g.memory? id=some memory:=by
    simp only [ExecutionGraph.memory?,here,Option.bind,MachineState.wgmmaReadEvent,Event.memory?,memory]
  have actualWait : g.asyncWait? wait=some
      (⟨(geometry params).threadId thread,33,1,1⟩,⟨.wgmma,0,.full⟩):=by
    simpa only [issuedClock] using waitHere
  refine ⟨⟨id,access,space,base,size,here,operation,issue,wait,?_,owned,actualWait,?_⟩⟩
  · exact ⟨issue,memory,⟨point,n,record,issuePoint,issueRecord,opHere,issueHere,sameThread,sameInstruction,identity,completion⟩,
      owned,memoryHere,rfl,rfl⟩
  · exact ⟨issue,⟨(geometry params).threadId thread,33,1,1⟩,⟨.wgmma,0,.full⟩,memory,
      required,owned,actualWait,memoryHere,Or.inl rfl⟩

/-- The actual completion control precedes the next actual mbarrier wait
in the same thread. This is program order by dynamic clocks,not list order. -/
theorem FirstReadCompletion.before_second_wait {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    {loop : ReadLoopEvidence e.execution} (read : FirstReadCompletion e w loop)
    (second : Nat) (secondHere : (w.graph e).event? second=some (successfulAcquireEvent params (coord params 8) 1 49)) :
    (w.graph e).po read.wait second:=by
  have firstPoint:=(w.graph e).async_wait_program_point read.wait _ _ read.waitHere
  have secondPoint:=(w.graph e).program_point_of_event second _
    ⟨(geometry params).threadId (coord params 8),49,0,0⟩ secondHere rfl
  exact (w.graph e).po_of_instruction_lt read.wait second _ _ firstPoint secondPoint rfl (by decide)

/-- The first real input read reaches a real stage1 wait through its own
required completion and ordinary source order. No bulk control edge is added. -/
theorem FirstReadCompletion.base_before_second_wait {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    {loop : ReadLoopEvidence e.execution} (read : FirstReadCompletion e w loop)
    (second : Nat) (secondHere : (w.graph e).event? second=some (successfulAcquireEvent params (coord params 8) 1 49)) :
    (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers read.id second:=by
  apply Rel.tc_trans
    ((w.graph e).copy_aware_base_subset_wgmma_base w.barriers w.mbarriers
      (Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr read.completed))))))))
  exact (w.graph e).po_into_wgmma_base w.barriers w.mbarriers (read.before_second_wait second secondHere)

#print axioms ReadLoopEvidence.first_read_completion
#print axioms FirstReadCompletion.before_second_wait
#print axioms FirstReadCompletion.base_before_second_wait
end HopperMatmul.DescriptorBootstrap
