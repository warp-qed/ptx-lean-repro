import Tests.Execution.TensorMapHistory.ConsumerCandidateSourceProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Invert the actual literal load,retaining its resolved shared state space
as well as its event/payload. No Oracle value or fresh-map premise is used. -/
theorem consumer_tail_load_source_shared (profile : MachineProfile) (oracle : Oracle)
    (steps start : Nat) (s : MachineState) (slot : Fin 2)
    (exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited)
    (atStart : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle start=s) (pc : s.pc=8+slot.val) (running : s.status=.running) :
    ∃ next access,MachineState.run consumerProgram (geometry 1) (coord 1) profile
        (memory 1) oracle (start+1)=next ∧
      next.events=s.events++[consumerTailReadEvent s access] ∧
      next.pc=9+slot.val ∧ next.instruction=s.instruction+1 ∧
      next.query=s.query+1 ∧ next.status=.running ∧
      access.footprint.space=.shared (thread 1).cta := by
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
  have shared : access.footprint.space=.shared (thread 1).cta := by
    obtain ⟨address,resolved,actualSpace,_⟩:=makeMemoryAccess_sound (memory 1) (thread 1) .sharedCTA raw encoded encoded.size access made
    have owner : address.space=.shared (thread 1).cta := by
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        AddressModel.truncate64_eq] at resolved
      cases resolved
      rfl
    exact actualSpace.trans owner
  have queryFrame : loadNextQuery s (geometry 1) (coord 1) (memory 1) (consumerTailLoad slot)=s.query+1 := by
    fin_cases slot <;> rfl
  refine ⟨next,access,atNext,eventFrame,?_,nextClock,nextQuery.trans queryFrame,nextStatus.trans running,shared⟩
  rw [nextPC,pc]
  omega

theorem completed_consumer_tail_source_shared (profile : MachineProfile) (oracle : Oracle)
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
      start+4≤steps ∧ access0.footprint.space=.shared (thread 1).cta ∧
      access1.footprint.space=.shared (thread 1).cta := by
  obtain ⟨first,access0,atFirst,events0,pc0,clock0,query0,status0,shared0⟩:=
    consumer_tail_load_source_shared profile oracle steps start s ⟨0,by decide⟩ exited atStart pc running
  obtain ⟨second,access1,atSecond,events1,pc1,clock1,query1,status1,shared1⟩:=
    consumer_tail_load_source_shared profile oracle steps (start+1) first ⟨1,by decide⟩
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
  refine ⟨first,second,access0,access1,atFirst,atSecond,clock0,?_,finalState,?_,by omega,shared0,shared1⟩
  · rw [clock1,clock0]
  · rw [finalState]
    change (second.events++[controlEvent second.instruction .relaxed .invalidate])++
      [⟨.program ⟨thread 1,second.instruction+1,0,0⟩,.threadExit⟩]=_
    rw [events1,events0]
    simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem completed_consumer_candidate_source_shared_tail (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (consumerKernel profile initial)) (complete : candidate.Complete) :
    ∃ map effects query rounds access0 access1,
      MachineState.readTensorMap2D (candidate.oracle (coord 1)) 0=.ok map ∧ map.valid ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
        (candidate.oracle (coord 1)) tmaSpec map 0 0 0 1=.ok (query,effects) ∧
      (∀ event∈effects,∃ memory,event.kind=.memory memory) ∧
      (∀ n<rounds,MachineState.readOracle (candidate.oracle (coord 1)) (query+n)=.ok (.predicate false)) ∧
      MachineState.readOracle (candidate.oracle (coord 1)) (query+rounds)=.ok (.predicate true) ∧
      candidate.events=consumerSourceEvents map effects rounds access0 access1 ∧
      12+2*rounds≤candidate.steps (coord 1) ∧
      access0.footprint.space=.shared (thread 1).cta ∧ access1.footprint.space=.shared (thread 1).cta := by
  obtain ⟨issuedState,map,effects,query,rounds,atSix,chosen,valid,data,events,pc,status,instruction,queries,
    earlier,selected,left,enough⟩:=completed_consumer_candidate_polling profile initial candidate complete
  let leave:=(consumerWaitResult (consumerFalseStates issuedState rounds) true).advance
  have frame:=consumer_false_states_frame issuedState pc status rounds
  have leavePC : leave.pc=8 := by
    change (consumerFalseStates issuedState rounds).pc+1+1=8
    rw [frame.1]
  have leaveStatus : leave.status=.running:=frame.2.1
  have leaveClock : leave.instruction=9+2*rounds := by
    change (consumerFalseStates issuedState rounds).instruction+1+1=9+2*rounds
    rw [frame.2.2.2,instruction]
    omega
  have afterEvents : leave.events=issuedState.events++
      (List.range rounds).map (fun n=>controlEvent (7+2*n) .acquire (.wait ⟨.primary,.parity 0,false,none⟩))++
      [controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)] := by
    change (consumerFalseStates issuedState rounds).events++
      [controlEvent (consumerFalseStates issuedState rounds).instruction .acquire (.wait ⟨.primary,.parity 0,true,none⟩)]=_
    rw [consumer_false_states_events issuedState pc status rounds,frame.2.2.2,instruction]
  have exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      (candidate.oracle (coord 1)) (candidate.steps (coord 1))).status=.exited:=complete (coord 1)
  obtain ⟨first,second,access0,access1,atFirst,atSecond,clock0,clock1,finalState,finalEvents,tailEnough,shared0,shared1⟩:=
    completed_consumer_tail_source_shared profile (candidate.oracle (coord 1)) (candidate.steps (coord 1))
      (8+2*rounds) leave exited left leavePC leaveStatus
  have firstClock : first.instruction=10+2*rounds := by
    rw [clock0,leaveClock]
    omega
  have secondClock : second.instruction=11+2*rounds := by
    rw [clock1,leaveClock]
    omega
  have exitClock : second.instruction+1=12+2*rounds := by
    rw [secondClock]
    omega
  have onlyMemory : ∀ event∈effects,∃ memory,event.kind=.memory memory :=
    MachineState.tma2DElements_effect_memory consumerArrived (geometry 1) (coord 1)
      (memory 1) (candidate.oracle (coord 1)) tmaSpec map 0 0 0 query effects data
  refine ⟨map,effects,query,rounds,access0,access1,chosen,valid,data,onlyMemory,earlier,selected,?_,by omega,shared0,shared1⟩
  rw [consumer_candidate_one_thread]
  change (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
    (candidate.oracle (coord 1)) (candidate.steps (coord 1))).events=_
  rw [afterEvents,events] at finalEvents
  simp only [consumerTailReadEvent] at finalEvents
  rw [leaveClock,firstClock,exitClock,secondClock] at finalEvents
  simpa only [consumerSourceEvents,consumerSourceReadEvent,List.append_assoc,List.cons_append,List.nil_append]
    using finalEvents

#print axioms consumer_tail_load_source_shared
#print axioms completed_consumer_tail_source_shared
#print axioms completed_consumer_candidate_source_shared_tail
end PTX.Model.Tests.TensorMapHistory
