import Kernels.HopperMatmulParam.SourceCtaOutputProof
import Kernels.HopperMatmulParam.SourceWgmmaClockProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The CTA invocation is at its actual issued-state clock plus commit/wait,
strictly inside the interpreter iteration, including arbitrary polling. -/
theorem IterationSnapshot.source_cta_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (admission : checkFoundationProgram program=.ok ()) :
    let instruction:=snapshot.computed.issued.instruction+2
    index+1 ≤ instruction ∧ instruction < index+snapshot.steps+1 := by
  have computedRunning : snapshot.computed.final.status=.running :=
    snapshot.refillData.source_status.symm.trans snapshot.refillRunning
  have control:=(multiply_controls_frame p thread snapshot.computed.issued).2.1
  have issuedRunning : snapshot.computed.issued.status=.running :=
    control.symm.trans computedRunning
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial) O
    admission (index+8+snapshot.computed.polls+5+1) (by
      change (runState p profile initial thread O _).status=.running
      rw [snapshot.computeRun.issuedRun]
      exact issuedRunning)
  change (runState p profile initial thread O _).instruction=_ at clock
  rw [snapshot.computeRun.issuedRun] at clock
  dsimp only
  rw [clock]
  unfold IterationSnapshot.steps ComputeSnapshot.steps
  constructor <;> omega

theorem LoopTrace.ordered_source_cta_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final)
    (admission : checkFoundationProgram program=.ok ()) (returning : Bool) :
    ∃ log : List SourceIteration,
      SourceIterationTrace tripCount counter log ∧
      log.Pairwise (fun first second=>first.2 < second.2) ∧
      (∀ iteration∈log,index+1 ≤ iteration.2) ∧
      sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events++log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    let instruction:=snapshot.computed.issued.instruction+2
    have bounds:=snapshot.source_cta_clock admission
    refine ⟨[(counter,instruction)],.finish counter instruction exit,by simp,?_,?_⟩
    · intro iteration member
      have same:=List.mem_singleton.mp member
      subst iteration
      exact bounds.1
    · simpa [instruction] using snapshot.source_cta_points returning
  | @advance index counter entry snapshot again count final tail ih=>
    obtain ⟨log,tests,ordered,lower,events⟩:=ih
    let instruction:=snapshot.computed.issued.instruction+2
    have bounds:=snapshot.source_cta_clock admission
    refine ⟨(counter,instruction)::log,.advance counter instruction again tests,?_,?_,?_⟩
    · apply List.Pairwise.cons _ ordered
      intro iteration member
      exact Nat.lt_of_lt_of_le bounds.2 (lower iteration member)
    · intro iteration member
      rcases List.mem_cons.mp member with same | rest
      · subst iteration
        exact bounds.1
      · have tailLower:=lower iteration rest
        omega
    · rw [events,snapshot.source_cta_points returning]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
      rfl


theorem RawExecutionSnapshot.source_cta_points_ordered
    {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (admission : checkFoundationProgram program=.ok ()) (returning : Bool) :
    (sourceCtaPoints returning snapshot.output.final.events).Pairwise
      (fun first second=>first.1.instruction < second.1.instruction) := by
  obtain ⟨log,tests,ordered,lower,loop⟩:=snapshot.loopTrace.ordered_source_cta_log admission returning
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  have events : sourceCtaPoints returning snapshot.output.final.events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2) := by
    change sourceCtaPoints returning (exitState p thread snapshot.output.written).events=_
    rw [source_cta_points_exit,snapshot.output.trace.source_cta_points returning,address,loop,
      snapshot.entry.source_cta_points matrixA matrixB pre steps complete returning]
  rw [events,List.singleton_append]
  apply List.Pairwise.cons
  · intro item member
    obtain ⟨iteration,here,rfl⟩:=List.mem_map.mp member
    have bound:=lower iteration here
    change firstBarrierSteps p thread+1 < iteration.2
    unfold firstBarrierSteps prefillSteps at *
    cases flag : producerFlag p thread <;> simp only [flag,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  · exact ordered.map (fun iteration : SourceIteration=>sourceCtaPoint p thread iteration.2) (fun first second before=>before)

theorem complete_thread_source_cta_points_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) (complete : (runState p profile initial thread O steps).status=.exited)
    (admission : checkFoundationProgram program=.ok ()) (returning : Bool) :
    (sourceCtaPoints returning (runState p profile initial thread O steps).events).Pairwise
      (fun first second=>first.1.instruction < second.1.instruction) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.source_cta_points_ordered matrixA matrixB pre complete admission returning

#print axioms IterationSnapshot.source_cta_clock
#print axioms LoopTrace.ordered_source_cta_log
#print axioms RawExecutionSnapshot.source_cta_points_ordered
#print axioms complete_thread_source_cta_points_ordered
end HopperMatmulParam
