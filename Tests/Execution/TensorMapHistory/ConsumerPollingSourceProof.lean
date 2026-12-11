import Tests.Execution.TensorMapHistory.ConsumerPollingStepSourceProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Repeated actual false wait/branch rounds,without supplying an Oracle. -/
def consumerFalseStates (s : MachineState) : Nat → MachineState
  | 0=>s
  | n+1=>consumerFalseRound (consumerFalseStates s n)

theorem consumer_false_states_frame (s : MachineState) (pc : s.pc=6)
    (running : s.status=.running) (rounds : Nat) :
    (consumerFalseStates s rounds).pc=6 ∧
    (consumerFalseStates s rounds).status=.running ∧
    (consumerFalseStates s rounds).query=s.query+rounds ∧
    (consumerFalseStates s rounds).instruction=s.instruction+2*rounds := by
  induction rounds with
  | zero=>exact ⟨pc,running,by rfl,by rfl⟩
  | succ n ih=>
    refine ⟨rfl,ih.2.1,?_,?_⟩
    · change (consumerFalseStates s n).query+1=s.query+(n+1)
      rw [ih.2.2.1]
      omega
    · change (consumerFalseStates s n).instruction+1+1=s.instruction+2*(n+1)
      rw [ih.2.2.2]
      omega

theorem consumer_false_states_events (s : MachineState) (pc : s.pc=6)
    (running : s.status=.running) (rounds : Nat) :
    (consumerFalseStates s rounds).events=s.events++(List.range rounds).map
      (fun n=>controlEvent (s.instruction+2*n) .acquire (.wait ⟨.primary,.parity 0,false,none⟩)) := by
  induction rounds with
  | zero=>simp [consumerFalseStates]
  | succ n ih=>
    have frame:=consumer_false_states_frame s pc running n
    change (consumerFalseStates s n).events++
      [controlEvent (consumerFalseStates s n).instruction .acquire (.wait ⟨.primary,.parity 0,false,none⟩)]=_
    rw [ih,frame.2.2.2]
    simp [List.range_succ,List.map_append,List.append_assoc]

/-- Every prefix whose actual wait queries were false follows these exact
states. This conditional source fact is used below to extract,rather than
assume,the false-query prefix of ANY completed execution. -/
theorem consumer_false_prefix (profile : MachineProfile) (oracle : Oracle)
    (start : Nat) (s : MachineState)
    (atStart : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle start=s) (pc : s.pc=6) (running : s.status=.running)
    (rounds : Nat)
    (answers : ∀ n<rounds,MachineState.readOracle oracle (s.query+n)=.ok (.predicate false)) :
    MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
      oracle (start+2*rounds)=consumerFalseStates s rounds := by
  revert answers
  induction rounds with
  | zero=>intro answers;simpa [consumerFalseStates] using atStart
  | succ n ih=>
    intro answers
    have previous:=ih (fun j hj=>answers j (by omega))
    have frame:=consumer_false_states_frame s pc running n
    have selected : MachineState.readOracle oracle (consumerFalseStates s n).query=.ok (.predicate false) := by
      rw [frame.2.2.1]
      exact answers n (by omega)
    have waited : MachineState.run consumerProgram (geometry 1) (coord 1) profile
        (memory 1) oracle (start+2*n+1)=consumerWaitResult (consumerFalseStates s n) false := by
      rw [MachineState.run,previous]
      exact consumer_wait_tick _ profile oracle frame.1 frame.2.1 false selected
    have time : start+2*(n+1)=start+2*n+1+1:=by omega
    rw [time,MachineState.run,waited]
    exact consumer_wait_branch_tick _ profile oracle frame.1 frame.2.1 false

/-- Partial correctness of the REAL polling control:every completed finite
execution has a first actual true wait,after exactly these false rounds.
No fixed delay,correct Oracle,totality or termination claim is assumed. -/
theorem completed_consumer_polling_prefix (profile : MachineProfile) (oracle : Oracle)
    (steps start : Nat) (s : MachineState)
    (exited : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle steps).status=.exited)
    (atStart : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle start=s) (pc : s.pc=6) (running : s.status=.running) :
    ∃ rounds,
      (∀ n<rounds,MachineState.readOracle oracle (s.query+n)=.ok (.predicate false)) ∧
      MachineState.readOracle oracle (s.query+rounds)=.ok (.predicate true) ∧
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
        oracle (start+2*rounds)=consumerFalseStates s rounds ∧
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
        oracle (start+2*rounds+1)=consumerWaitResult (consumerFalseStates s rounds) true ∧
      MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1)
        oracle (start+2*rounds+2)=(consumerWaitResult (consumerFalseStates s rounds) true).advance ∧
      start+2*rounds+2<steps := by
  classical
  have escape : ∃ n,MachineState.readOracle oracle (s.query+n)≠.ok (.predicate false) := by
    by_contra none
    have allFalse : ∀ n,MachineState.readOracle oracle (s.query+n)=.ok (.predicate false) := by
      intro n
      by_contra different
      exact none ⟨n,different⟩
    have atLarge:=consumer_false_prefix profile oracle start s atStart pc running steps
      (fun n bound=>allFalse n)
    have stillRunning : (MachineState.run consumerProgram (geometry 1) (coord 1)
        profile (memory 1) oracle (start+2*steps)).status=.running := by
      rw [atLarge]
      exact (consumer_false_states_frame s pc running steps).2.1
    have impossible:=MachineState.running_index_before_exit consumerProgram (geometry 1)
      (coord 1) profile (memory 1) oracle steps (start+2*steps) exited stillRunning
    omega
  let rounds:=Nat.find escape
  have different : MachineState.readOracle oracle (s.query+rounds)≠.ok (.predicate false):=Nat.find_spec escape
  have earlier : ∀ n<rounds,MachineState.readOracle oracle (s.query+n)=.ok (.predicate false) := by
    intro n bound
    by_contra wrong
    exact (Nat.find_min escape bound) wrong
  have before:=consumer_false_prefix profile oracle start s atStart pc running rounds earlier
  have frame:=consumer_false_states_frame s pc running rounds
  have atRunning : (MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle (start+2*rounds)).status=.running := by
    rw [before]
    exact frame.2.1
  have bound:=MachineState.running_index_before_exit consumerProgram (geometry 1)
    (coord 1) profile (memory 1) oracle steps (start+2*rounds) exited atRunning
  have fetched : consumerProgram[(MachineState.run consumerProgram (geometry 1)
      (coord 1) profile (memory 1) oracle (start+2*rounds)).pc]?=some ⟨none,.mbarrier barrierWait⟩ := by
    rw [before,frame.1]
    rfl
  obtain ⟨next,evaluated,waited⟩:=MachineState.run_unconditional_opcode_success_of_exit
    consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle steps
      (start+2*rounds) (.mbarrier barrierWait) exited bound atRunning fetched
  rw [before] at evaluated
  change (consumerFalseStates s rounds).evalMBarrier (geometry 1) (coord 1)
    (memory 1) oracle barrierWait=.ok next at evaluated
  obtain ⟨answer,selected,same⟩:=consumer_wait_success_source _ next oracle evaluated
  have trueAnswer : answer=true := by
    cases answer with
    | false=>
      have selectedAt : MachineState.readOracle oracle (s.query+rounds)=.ok (.predicate false) := by
        rw [←frame.2.2.1]
        exact selected
      exact False.elim (different selectedAt)
    | true=>rfl
  subst answer
  rw [same] at waited
  have selectedAt : MachineState.readOracle oracle (s.query+rounds)=.ok (.predicate true) := by
    rw [←frame.2.2.1]
    exact selected
  have left : MachineState.run consumerProgram (geometry 1) (coord 1) profile
      (memory 1) oracle (start+2*rounds+2)=(consumerWaitResult (consumerFalseStates s rounds) true).advance := by
    change MachineState.tick consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle
      (MachineState.run consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle (start+2*rounds+1))=_
    rw [waited]
    exact consumer_wait_branch_tick _ profile oracle frame.1 frame.2.1 true
  have leftRunning : (MachineState.run consumerProgram (geometry 1) (coord 1)
      profile (memory 1) oracle (start+2*rounds+2)).status=.running := by
    rw [left]
    exact frame.2.1
  have enough:=MachineState.running_index_before_exit consumerProgram (geometry 1)
    (coord 1) profile (memory 1) oracle steps (start+2*rounds+2) exited leftRunning
  exact ⟨rounds,earlier,selectedAt,before,waited,left,enough⟩

#print axioms consumer_false_states_frame
#print axioms consumer_false_states_events
#print axioms consumer_false_prefix
#print axioms completed_consumer_polling_prefix
end PTX.Model.Tests.TensorMapHistory
