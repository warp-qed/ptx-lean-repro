import Tests.Execution.TensorMapHistory.ConsumerCandidatePollingSourceProof
import Common.Proof.Execution.Memory.MemoryDataRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def consumerTailLoad (slot : Fin 2) : ScalarLoad :=
  ⟨.unsigned .w64,.sharedCTA,⟨.weak,none,.generic⟩,slot.val+1,
    ⟨.immediate (.bits 64 0),BitVec.ofNat 32 (8*slot.val)⟩⟩

def consumerTailReadEvent (s : MachineState) (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  ⟨.program ⟨thread 1,s.instruction,0,0⟩,
    .memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some access,none⟩⟩

/-- Each real post-wait load adds exactly its own memory event,under ANY
complete run. The memory payload/access is actual and remains unknown. -/
theorem consumer_tail_load_source (profile : MachineProfile) (oracle : Oracle)
    (steps start : Nat) (s : MachineState) (slot : Fin 2)
    (exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited)
    (atStart : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle start=s) (pc : s.pc=8+slot.val) (running : s.status=.running) :
    ∃ next access,MachineState.run consumerProgram (geometry 1) (coord 1) profile
        (memory 1) oracle (start+1)=next ∧
      next.events=s.events++[consumerTailReadEvent s access] ∧
      next.pc=9+slot.val ∧ next.instruction=s.instruction+1 ∧
      next.query=s.query+1 ∧ next.status=.running := by
  have currentRunning : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle start).status=.running := by rw [atStart];exact running
  have bound:=MachineState.running_index_before_exit consumerProgram (geometry 1)
    (coord 1) profile (memory 1) oracle steps start exited currentRunning
  have fetched : consumerProgram[(MachineState.run consumerProgram (geometry 1)
      (coord 1) profile (memory 1) oracle start).pc]?=some ⟨none,.load (consumerTailLoad slot)⟩ := by
    rw [atStart,pc]
    fin_cases slot <;> rfl
  obtain ⟨next,evaluated,atNext⟩:=MachineState.run_unconditional_load_success_of_exit
    consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle steps start
      (consumerTailLoad slot) exited bound currentRunning fetched
  rw [atStart] at evaluated
  obtain ⟨raw,value,encoded,access,pointer,input,typed,encoding,size,proxy,made,space,well,nextState⟩:=
    MachineState.evalLoad_data_provenance s next (geometry 1) (coord 1) (memory 1)
      oracle (consumerTailLoad slot) evaluated
  obtain ⟨_,_,nextPC,nextClock,nextQuery,nextStatus,rest⟩:=
    MachineState.evalLoad_state_frame s next (geometry 1) (coord 1) (memory 1)
      oracle (consumerTailLoad slot) evaluated
  have eventFrame : next.events=s.events++[consumerTailReadEvent s access] := by
    rw [nextState,MachineState.writeMemoryValue_events]
    rfl
  have queryFrame : loadNextQuery s (geometry 1) (coord 1) (memory 1) (consumerTailLoad slot)=s.query+1 := by
    fin_cases slot <;> rfl
  refine ⟨next,access,atNext,eventFrame,?_,nextClock,nextQuery.trans queryFrame,nextStatus.trans running⟩
  rw [nextPC,pc]
  omega

def consumerInvalidation (s : MachineState) : MachineState :=
  {s with events:=s.events++[controlEvent s.instruction .relaxed .invalidate]}.advance

theorem consumer_inval_address (s : MachineState) :
    s.mbarrierAddress (geometry 1) (coord 1) (memory 1) barrierInval=.ok barrierAddress := by
  have pointer : s.memoryPointer (geometry 1) (coord 1) barrierInval.address=.ok 128:=rfl
  unfold MachineState.mbarrierAddress
  rw [pointer]
  simp only [bind,Except.bind]
  have access : makeMemoryAccess (memory 1) ((geometry 1).threadId (coord 1))
      barrierInval.space 128 ⟨8,by decide,fun _=>.bits 0⟩ 8=.ok barrierAccess:=barrier_access
  rw [access]
  rfl

theorem consumer_inval_evaluation (s : MachineState) (oracle : Oracle) :
    s.evalMBarrier (geometry 1) (coord 1) (memory 1) oracle barrierInval=.ok (consumerInvalidation s) := by
  have address:=consumer_inval_address s
  have form : decide barrierInval.formValid=true:=by decide
  have token : decide (barrierInval.tokenTargetValid ((geometry 1).threadId (coord 1)) barrierAddress)=true:=by decide
  unfold MachineState.evalMBarrier
  simp only [form,Bool.not_true,Bool.false_eq_true,reduceIte]
  rw [address]
  simp [barrierInval,token,MBarrierInstruction.tokenTargetValid,MBarrierRecord.qualifiersValid,
    consumerInvalidation,controlEvent,barrierAddress,thread,
    MachineState.advance,pure,bind,Except.bind,Except.pure]
  all_goals exact decide_eq_true True.intro

def consumerExit (s : MachineState) : MachineState :=
  {s.advance with status:=.exited,events:=s.events++
    [⟨.program ⟨thread 1,s.instruction,0,0⟩,.threadExit⟩]}

theorem consumer_exit_tick (s : MachineState) (profile : MachineProfile) (oracle : Oracle)
    (pc : s.pc=11) (running : s.status=.running) :
    MachineState.tick consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle s=consumerExit s := by
  simp [MachineState.tick,pc,running,consumerProgram,MachineState.step,MachineState.evalOpcode,
    MachineState.evalScalar,consumerExit,thread,pure,bind,Except.bind,Except.pure]

/-- There are exactly two memory events,invalidation and exit after the
first successful wait/branch. All are from the SAME completed actual run;
no extra barrier/arrival/expect_tx can be hidden in this suffix. -/
theorem completed_consumer_tail_source (profile : MachineProfile) (oracle : Oracle)
    (steps start : Nat) (s : MachineState)
    (exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited)
    (atStart : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle start=s) (pc : s.pc=8) (running : s.status=.running) :
    ∃ first second access0 access1,
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle (start+1)=first ∧
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle (start+2)=second ∧
      first.instruction=s.instruction+1 ∧ second.instruction=s.instruction+2 ∧
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle steps=
        consumerExit (consumerInvalidation second) ∧
      (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle steps).events=
        s.events++[consumerTailReadEvent s access0,consumerTailReadEvent first access1,
          controlEvent second.instruction .relaxed .invalidate,
          ⟨.program ⟨thread 1,second.instruction+1,0,0⟩,.threadExit⟩] ∧
      start+4≤steps := by
  obtain ⟨first,access0,atFirst,events0,pc0,clock0,query0,status0⟩:=
    consumer_tail_load_source profile oracle steps start s ⟨0,by decide⟩ exited atStart pc running
  obtain ⟨second,access1,atSecond,events1,pc1,clock1,query1,status1⟩:=
    consumer_tail_load_source profile oracle steps (start+1) first ⟨1,by decide⟩
      exited atFirst pc0 status0
  have time2 : start+1+1=start+2:=by omega
  rw [time2] at atSecond
  have atThird : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle (start+3)=consumerInvalidation second := by
    change MachineState.tick consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle
      (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle (start+2))=_
    rw [atSecond]
    simp only [MachineState.tick,status1,pc1]
    change second.step (geometry 1) (coord 1) profile (memory 1) oracle ⟨none,.mbarrier barrierInval⟩=_
    simp [MachineState.step,status1,MachineState.evalOpcode,consumer_inval_evaluation]
  have thirdPC : (consumerInvalidation second).pc=11 := by
    change second.pc+1=11
    rw [pc1] <;> rfl
  have thirdStatus : (consumerInvalidation second).status=.running:=status1
  have atFourth : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle (start+4)=consumerExit (consumerInvalidation second) := by
    change MachineState.tick consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle
      (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle (start+3))=_
    rw [atThird]
    exact consumer_exit_tick _ profile oracle thirdPC thirdStatus
  have thirdRunning : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle (start+3)).status=.running := by rw [atThird];exact thirdStatus
  have bound:=MachineState.running_index_before_exit consumerProgram (geometry 1)
    (coord 1) profile (memory 1) oracle steps (start+3) exited thirdRunning
  have fourthExited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle (start+4)).status=.exited := by rw [atFourth];rfl
  have frozen:=MachineState.run_after_exit consumerProgram (geometry 1) (coord 1)
    profile (memory 1) oracle (start+4) (steps-(start+4)) fourthExited
  have total : start+4+(steps-(start+4))=steps:=by omega
  rw [total] at frozen
  have finalState:=frozen.trans atFourth
  refine ⟨first,second,access0,access1,atFirst,atSecond,clock0,?_,finalState,?_,by omega⟩
  · rw [clock1,clock0]
  · rw [finalState]
    change (second.events++[controlEvent second.instruction .relaxed .invalidate])++
      [⟨.program ⟨thread 1,second.instruction+1,0,0⟩,.threadExit⟩]=_
    rw [events1,events0]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

#print axioms consumer_tail_load_source
#print axioms consumer_inval_evaluation
#print axioms consumer_exit_tick
#print axioms completed_consumer_tail_source
end PTX.Model.Tests.TensorMapHistory
