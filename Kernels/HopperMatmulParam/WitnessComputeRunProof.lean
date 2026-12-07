import Kernels.HopperMatmulParam.WitnessComputeOracleProof
import Kernels.HopperMatmulParam.ComputeSnapshotProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- A chosen successful poll executes the two source instructions without
assuming that the entire kernel has already terminated. Its global phase
and copy-completion legality remain obligations of Consistent. -/
theorem successful_poll_forward
    (p : Params) (profile : MachineProfile) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) (s : MachineState) (index : Nat)
    (inputs : WaitInputs counter s) (reached : runState p profile initial thread O index=s)
    (pc : s.pc=32) (running : s.status=.running)
    (answer : O s.query=.scalar (.predicate true)) :
    runState p profile initial thread O (index+2)=pollResult p thread counter true s:=by
  have evaluated:=actual_wait p initial thread O counter true s inputs answer
  have waited:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    s (waitResult p thread counter true s) (.mbarrier waitSpec) reached running
    (by rw [pc];exact wait_source) evaluated
  change runState p profile initial thread O (index+1)=_ at waited
  change MachineState.tick program (geometry p) thread profile (memory p initial) O
    (runState p profile initial thread O (index+1))=_
  rw [waited]
  have hs : (waitResult p thread counter true s).status=.running:=running
  have hp : (waitResult p thread counter true s).pc=33:=by
    change s.pc+1=33
    omega
  simp only [MachineState.tick,hs,hp,wait_branch_source]
  exact actual_wait_branch p initial profile thread O counter true s running

/-- Forward execution from loop entry to the actual WGMMA instruction. The
only external choice is the ordinary poll answer. No Complete assumption. -/
theorem actual_to_multiply_forward
    (p : Params) (profile : MachineProfile) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) (s : MachineState) (index : Nat)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=24)
    (running : s.status=.running) (hc : s.registers 6=some (.bits 32 counter))
    (answer : O s.query=.scalar (.predicate true)) :
    let waited:=pollResult p thread counter true (stagePrefix counter s 8)
    let input:=descriptorPrefix counter waited 5
    runState p profile initial thread O (index+15)=input ∧
      WaitTrace p thread O counter (stagePrefix counter s 8) 2 waited ∧
      input.pc=39 ∧ input.status=.running ∧ input.query=s.query+1 ∧
      input.registers 23=some (.bits 64 (tileDescriptor (aBufferStart (stageIndex counter))).raw) ∧
      input.registers 24=some (.bits 64 (tileDescriptor (bBufferStart (stageIndex counter))).raw) ∧
      (∀ element : Fin 4,input.registers (30+element.val)=s.registers (30+element.val)):=by
  dsimp only
  let controlled:=stagePrefix counter s 8
  let waited:=pollResult p thread counter true controlled
  let input:=descriptorPrefix counter waited 5
  have controlRun:=run_stage_control p initial profile thread O counter s index pc running hc reached 8 (by decide)
  have controlFrame:=stage_frame counter s 8 (by decide)
  have controlPC : controlled.pc=32:=by rw [controlFrame.1,pc]
  have controlRunning : controlled.status=.running:=controlFrame.2.1.trans running
  have waitAnswer : O controlled.query=.scalar (.predicate true):=by rw [controlFrame.2.2.1];exact answer
  have waitRun:=successful_poll_forward p profile initial thread O counter controlled (index+8)
    (stage_wait_inputs counter s) controlRun controlPC controlRunning waitAnswer
  have trace : WaitTrace p thread O counter controlled 2 waited:=.success controlled waitAnswer
  have waitFrame:=poll_frame p thread counter true controlled
  have waitPC : waited.pc=34:=by simpa only [reduceIte,controlPC] using waitFrame.1
  have waitRunning : waited.status=.running:=waitFrame.2.1.trans controlRunning
  have waitedStage : waited.registers 8=some (.bits 32 (stageWord counter)):=
    (trace.register_frame 8 (by decide)).trans (stage_registers counter s).1
  have inputRun:=run_descriptor_control p initial profile thread O counter waited (index+8+2)
    waitPC waitRunning waitedStage waitRun 5 (by decide)
  have frame:=descriptor_frame counter waited 5 (by decide)
  have values:=descriptor_registers counter waited
  refine ⟨by simpa only [Nat.add_assoc] using inputRun,trace,?_,frame.2.1.trans waitRunning,?_,?_,?_,?_⟩
  · rw [frame.1,waitPC]
  · rw [frame.2.2.1,waitFrame.2.2.1,controlFrame.2.2.1]
  · rw [values.1,(actual_descriptor_words counter).1]
  · rw [values.2,(actual_descriptor_words counter).2]
  · intro element
    have bound:=element.isLt
    exact (descriptor_register_frame counter waited (30+element.val) (show (30+element.val:Nat)≠23 by omega) (show (30+element.val:Nat)≠24 by omega) (show (30+element.val:Nat)≠25 by omega)).trans
      ((trace.register_frame (30+element.val) (show (30+element.val:Nat)≠1 by omega)).trans (stage_preserves_accumulators counter s element))

/-- Execute one real source compute block: eight stage instructions, a
successful two-instruction poll, five descriptor instructions, WGMMA, commit,
wait-group and CTA barrier. This constructs 19 actual instruction steps;
full memory, synchronization and numerical legality are still global duties. -/
theorem actual_compute_forward
    (p : Params) (profile : MachineProfile) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) (s : MachineState) (index : Nat)
    (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ) (accumulator result : Fin 4 → ℝ)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=24)
    (running : s.status=.running) (hc : s.registers 6=some (.bits 32 counter))
    (accumulators : ∀ element : Fin 4,s.registers (30+element.val)=some (.real .f32 (accumulator element)))
    (waitAnswer : O s.query=.scalar (.predicate true))
    (aAnswers : ∀ i : Fin 8,O (s.query+1+i.val)=.scalar (.real .f16 (aValues i)))
    (bAnswers : ∀ i : Fin 1,O (s.query+9+i.val)=.scalar (.real .f16 (bValues i)))
    (dAnswers : ∀ i : Fin 4,O (s.query+10+i.val)=.scalar (.real .f32 (result i))) :
    ∃ snapshot : ComputeSnapshot p initial thread O counter s,
      snapshot.polls=2 ∧ snapshot.steps=19 ∧
      runState p profile initial thread O (index+19)=snapshot.final ∧
      snapshot.final.pc=43 ∧ snapshot.final.status=.running ∧ snapshot.final.query=s.query+14 ∧
      snapshot.data.a.values=aValues ∧ (fun i=>(snapshot.data.b i).2)=bValues ∧
      snapshot.data.accumulator=accumulator ∧ snapshot.data.result=result ∧ snapshot.data.accumulate=true:=by
  let waited:=pollResult p thread counter true (stagePrefix counter s 8)
  let input:=descriptorPrefix counter waited 5
  obtain ⟨inputRun,trace,inputPC,inputRunning,inputQuery,aRegister,bRegister,accumulatorFrame⟩:=
    actual_to_multiply_forward p profile initial thread O counter s index reached pc running hc waitAnswer
  have inputAccumulators : ∀ element : Fin 4,input.registers (30+element.val)=some (.real .f32 (accumulator element)):=by
    intro element
    exact (accumulatorFrame element).trans (accumulators element)
  obtain ⟨issued,data,evaluation,valid,query,aValue,bValue,cValue,dValue,accumulate⟩:=
    actual_wgmma_issue_exists p initial thread input O counter aValues bValues accumulator result
      aRegister bRegister inputAccumulators
      (by intro i;rw [inputQuery];exact aAnswers i)
      (by intro i;rw [inputQuery];exact bAnswers i)
      (by intro i;rw [inputQuery];exact dAnswers i)
  have issuedRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O (index+15)
    input issued (.wgmma multiplySpec) inputRun inputRunning
    (by rw [inputPC];exact multiply_source) evaluation
  have dataFrame:=multiply_data_frame p thread input data
  have issuedPC : issued.pc=40:=by rw [valid.nextState,dataFrame.1,inputPC]
  have issuedRunning : issued.status=.running:=by rw [valid.nextState,dataFrame.2.1];exact inputRunning
  have controlsRun:=run_multiply_controls p initial profile thread O (index+15+1) issued issuedRun issuedPC issuedRunning
  have controlsFrame:=multiply_controls_frame p thread issued
  let snapshot : ComputeSnapshot p initial thread O counter s:=⟨2,waited,issued,data,trace,valid⟩
  refine ⟨snapshot,rfl,rfl,?_,?_,?_,?_,aValue,bValue,cValue,dValue,accumulate⟩
  · simpa only [Nat.add_assoc,ComputeSnapshot.final,snapshot,computedState] using controlsRun
  · exact controlsFrame.1.trans (by rw [issuedPC])
  · exact controlsFrame.2.1.trans issuedRunning
  · change (computedState p thread issued).query=s.query+14
    unfold computedState
    rw [controlsFrame.2.2.1,query]
    change (descriptorPrefix counter waited 5).query+13=s.query+14
    rw [inputQuery]

#print axioms successful_poll_forward
#print axioms actual_to_multiply_forward
#print axioms actual_compute_forward
end HopperMatmulParam.Witness
