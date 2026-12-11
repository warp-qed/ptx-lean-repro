import Tests.Execution.TensorMapHistory.ConsumerUnknownMapDataSourceProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The literal wait's address is independent of registers,query,PC and
unknown tensor-map contents. -/
theorem consumer_wait_address (s : MachineState) :
    s.mbarrierAddress (geometry 1) (coord 1) (memory 1) barrierWait=.ok barrierAddress := by
  have pointer : s.memoryPointer (geometry 1) (coord 1) barrierWait.address=.ok 128:=rfl
  unfold MachineState.mbarrierAddress
  rw [pointer]
  simp only [bind,Except.bind]
  have access : makeMemoryAccess (memory 1) ((geometry 1).threadId (coord 1))
      barrierWait.space 128 ⟨8,by decide,fun _=>.bits 0⟩ 8=.ok barrierAccess:=barrier_access
  rw [access]
  rfl

def consumerWaitResult (s : MachineState) (answer : Bool) : MachineState :=
  (({s with query:=s.query+1,events:=s.events++
    [controlEvent s.instruction .acquire (.wait ⟨.primary,.parity 0,answer,none⟩)]}).write 3 (.predicate answer)).advance

/-- This is an equality of the ACTUAL evaluator,including its error path.
The next Oracle value is not restricted to success or to false. -/
theorem consumer_wait_evaluation (s : MachineState) (oracle : Oracle) :
    s.evalMBarrier (geometry 1) (coord 1) (memory 1) oracle barrierWait=
      (do let value←MachineState.readOracle oracle s.query
          match value with
          | .predicate answer=>pure (consumerWaitResult s answer)
          | _=>throw MachineFault.oracleType) := by
  have address:=consumer_wait_address s
  have form : decide barrierWait.formValid=true:=by decide
  have token : decide (barrierWait.tokenTargetValid ((geometry 1).threadId (coord 1)) barrierAddress)=true:=by decide
  unfold MachineState.evalMBarrier
  simp only [form,Bool.not_true,Bool.false_eq_true,reduceIte]
  rw [address]
  simp only [bind,Except.bind,token,Bool.not_true,Bool.false_eq_true,reduceIte]
  cases result : MachineState.readOracle oracle s.query with
  | error fault=>simp [barrierWait,result,operand,bits,throw,throwThe,bind,Except.bind,pure,Except.pure] <;> rfl
  | ok value=>
    cases value with
    | bits width word=>simp [barrierWait,result,operand,bits,throw,throwThe,bind,Except.bind,pure,Except.pure] <;> rfl
    | real format value=>simp [barrierWait,result,operand,bits,throw,throwThe,bind,Except.bind,pure,Except.pure] <;> rfl
    | packedReal format lanes values=>simp [barrierWait,result,operand,bits,throw,throwThe,bind,Except.bind,pure,Except.pure] <;> rfl
    | predicate answer=>
      cases answer <;>
        simp [barrierWait,result,operand,bits,MBarrierRecord.qualifiersValid,
          consumerWaitResult,controlEvent,barrierAddress,thread,
          MachineState.write,MachineState.advance,bind,Except.bind,pure,Except.pure]

/-- A successful actual wait necessarily supplies a Boolean query and the
corresponding exact frame. This is extracted,not added to Kernel Pre. -/
theorem consumer_wait_success_source (s next : MachineState) (oracle : Oracle)
    (success : s.evalMBarrier (geometry 1) (coord 1) (memory 1) oracle barrierWait=.ok next) :
    ∃ answer,MachineState.readOracle oracle s.query=.ok (.predicate answer) ∧
      next=consumerWaitResult s answer := by
  rw [consumer_wait_evaluation] at success
  cases result : MachineState.readOracle oracle s.query with
  | error fault=>simp [result,bind,Except.bind] at success
  | ok value=>
    cases value with
    | bits width word=>simp [result,bind,Except.bind,throw,throwThe] at success
    | real format value=>simp [result,bind,Except.bind,throw,throwThe] at success
    | packedReal format lanes values=>simp [result,bind,Except.bind,throw,throwThe] at success
    | predicate answer=>
      refine ⟨answer,rfl,?_⟩
      simpa [result,bind,Except.bind,pure,Except.pure] using success.symm

/-- One failed wait followed by its actual taken branch. -/
def consumerFalseRound (s : MachineState) : MachineState :=
  {(consumerWaitResult s false).advance with pc:=6}

theorem consumer_wait_tick (s : MachineState) (profile : MachineProfile) (oracle : Oracle)
    (pc : s.pc=6) (running : s.status=.running) (answer : Bool)
    (selected : MachineState.readOracle oracle s.query=.ok (.predicate answer)) :
    MachineState.tick consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle s=
      consumerWaitResult s answer := by
  have evaluated : s.evalMBarrier (geometry 1) (coord 1) (memory 1) oracle barrierWait=
      .ok (consumerWaitResult s answer) := by
    rw [consumer_wait_evaluation,selected]
    rfl
  simp only [MachineState.tick,running,pc]
  change s.step (geometry 1) (coord 1) profile (memory 1) oracle ⟨none,.mbarrier barrierWait⟩=_
  simp [MachineState.step,running,MachineState.evalOpcode,evaluated]

theorem consumer_wait_branch_tick (s : MachineState) (profile : MachineProfile) (oracle : Oracle)
    (pc : s.pc=6) (running : s.status=.running) (answer : Bool) :
    MachineState.tick consumerProgram (geometry 1) (coord 1) profile (memory 1) oracle
      (consumerWaitResult s answer)=
      if answer then (consumerWaitResult s answer).advance else consumerFalseRound s := by
  cases answer <;>
    simp [consumerWaitResult,consumerFalseRound,MachineState.tick,MachineState.step,
      MachineState.predicate,MachineState.evalOpcode,MachineState.evalScalar,
      MachineState.write,MachineState.advance,pc,running,consumerProgram,put,
      pure,bind,Except.bind,Except.pure]

#print axioms consumer_wait_address
#print axioms consumer_wait_evaluation
#print axioms consumer_wait_success_source
#print axioms consumer_wait_tick
#print axioms consumer_wait_branch_tick
end PTX.Model.Tests.TensorMapHistory
