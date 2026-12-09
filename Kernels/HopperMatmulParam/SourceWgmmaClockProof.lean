import Kernels.HopperMatmulParam.SourceWgmmaOutputProof
import Common.Proof.Execution.Trace.RunClockRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem RefillData.source_status {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final) :
    final.status=entry.status := by
  have dispatch : (refillDispatch counter tripCount producer entry).status=entry.status := by
    cases flag : refillFlag counter tripCount <;> cases producer <;>
      simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
        refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · rw [dataB.status,dataA.status,firstEq]
    exact dispatch
  · rw [finalEq]
    exact dispatch

/-- The actual issue clock is anchored to its interpreter run position,
without requiring loaded T or an operand payload to equal intended inputs. -/
theorem IterationSnapshot.source_wgmma_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (admission : checkFoundationProgram program=.ok ()) :
    let instruction:=(descriptorPrefix counter snapshot.computed.waited 5).instruction
    index+1 ≤ instruction ∧ instruction < index+snapshot.steps+1 := by
  have computedRunning : snapshot.computed.final.status=.running :=
    snapshot.refillData.source_status.symm.trans snapshot.refillRunning
  have control:=(multiply_controls_frame p thread snapshot.computed.issued).2.1
  have data:=(multiply_data_frame p thread (descriptorPrefix counter snapshot.computed.waited 5)
    snapshot.computed.data).2.1
  have inputRunning : (descriptorPrefix counter snapshot.computed.waited 5).status=.running := by
    rw [←data,←snapshot.computed.valid.nextState]
    exact control.symm.trans computedRunning
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial) O
    admission (index+8+snapshot.computed.polls+5) (by
      change (runState p profile initial thread O _).status=.running
      rw [snapshot.computeRun.inputRun]
      exact inputRunning)
  change (runState p profile initial thread O _).instruction=_ at clock
  rw [snapshot.computeRun.inputRun] at clock
  dsimp only
  rw [clock]
  unfold IterationSnapshot.steps ComputeSnapshot.steps
  constructor <;> omega

theorem LoopTrace.ordered_source_wgmma_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final)
    (admission : checkFoundationProgram program=.ok ()) :
    ∃ log : List SourceIteration,
      SourceIterationTrace tripCount counter log ∧
      log.Pairwise (fun first second=>first.2 < second.2) ∧
      (∀ iteration∈log,index+1 ≤ iteration.2) ∧
      sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events++log.map (sourceComputePoint p thread) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    let instruction:=(descriptorPrefix counter snapshot.computed.waited 5).instruction
    have bounds:=snapshot.source_wgmma_clock admission
    refine ⟨[(counter,instruction)],.finish counter instruction exit,by simp,?_,?_⟩
    · intro iteration member
      have same:=List.mem_singleton.mp member
      subst iteration
      exact bounds.1
    · simpa [instruction] using snapshot.source_wgmma_points
  | @advance index counter entry snapshot again count final tail ih=>
    obtain ⟨log,tests,ordered,lower,events⟩:=ih
    let instruction:=(descriptorPrefix counter snapshot.computed.waited 5).instruction
    have bounds:=snapshot.source_wgmma_clock admission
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
    · rw [events,snapshot.source_wgmma_points]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
      rfl

theorem RawExecutionSnapshot.source_wgmma_points_ordered
    {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (admission : checkFoundationProgram program=.ok ()) :
    (sourceWgmmaPoints snapshot.output.final.events).Pairwise
      (fun first second=>first.instruction < second.instruction) := by
  obtain ⟨log,tests,ordered,lower,loop⟩:=snapshot.loopTrace.ordered_source_wgmma_log admission
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  have events : sourceWgmmaPoints snapshot.output.final.events=log.map (sourceComputePoint p thread) := by
    change sourceWgmmaPoints (exitState p thread snapshot.output.written).events=_
    rw [source_wgmma_points_exit,snapshot.output.trace.source_wgmma_points,address,loop,
      snapshot.entry.source_wgmma_points matrixA matrixB pre steps complete,List.nil_append]
  rw [events]
  exact ordered.map (sourceComputePoint p thread) (fun first second before=>before)

theorem complete_thread_source_wgmma_points_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (thread : ThreadCoord (geometry p))
    (O : Oracle) (steps : Nat) (complete : (runState p profile initial thread O steps).status=.exited)
    (admission : checkFoundationProgram program=.ok ()) :
    (sourceWgmmaPoints (runState p profile initial thread O steps).events).Pairwise
      (fun first second=>first.instruction < second.instruction) := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile matrixA matrixB pre thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.source_wgmma_points_ordered matrixA matrixB pre complete admission

#print axioms RefillData.source_status
#print axioms IterationSnapshot.source_wgmma_clock
#print axioms LoopTrace.ordered_source_wgmma_log
#print axioms RawExecutionSnapshot.source_wgmma_points_ordered
#print axioms complete_thread_source_wgmma_points_ordered
end HopperMatmulParam
