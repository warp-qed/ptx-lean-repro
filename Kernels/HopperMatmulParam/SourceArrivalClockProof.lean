import Kernels.HopperMatmulParam.SourceArrivalLoopProof
import Common.Proof.Execution.Trace.RunClockRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem refill_dispatch_instruction (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) :
    (refillDispatch counter tripCount producer state).instruction=
      state.instruction+refillSteps counter tripCount producer := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillSteps,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]

theorem RefillData.source_instruction {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final) :
    final.instruction=entry.instruction+refillTotalSteps counter tripCount producer := by
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · rw [dataB.instruction,dataA.instruction,firstEq]
    change (refillDispatch counter tripCount producer entry).instruction+1+1+1=_
    rw [refill_dispatch_instruction]
    simp [refillTotalSteps,active,Nat.add_assoc]
  · rw [finalEq,refill_dispatch_instruction]
    simp [refillTotalSteps,inactive]

/-- The real dynamic source position of a refill dispatch is strictly inside
its actual iteration. Runtime instruction counting anchors it to runState;
the proof log's clock cannot be chosen independently. -/
theorem IterationSnapshot.source_arrival_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (admission : checkFoundationProgram program=.ok ()) :
    let instruction:=(refillDispatch counter tripCount producer snapshot.computed.final).instruction
    index+1 ≤ instruction ∧ instruction < index+snapshot.steps+1 := by
  have actual:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial) O
    admission (index+snapshot.computed.steps+refillTotalSteps counter tripCount producer)
    (by change (runState p profile initial thread O _).status=.running
        rw [snapshot.refillRun];exact snapshot.refillRunning)
  change (runState p profile initial thread O _).instruction=_ at actual
  rw [snapshot.refillRun,snapshot.refillData.source_instruction] at actual
  have computed : snapshot.computed.final.instruction=index+snapshot.computed.steps+1 := by omega
  have smaller : refillSteps counter tripCount producer ≤ refillTotalSteps counter tripCount producer := by
    unfold refillTotalSteps
    omega
  dsimp only
  rw [refill_dispatch_instruction,computed]
  unfold IterationSnapshot.steps
  constructor <;> omega

/-- The ordered log is derived from actual run positions, including arbitrary
poll counts. This supplies the source-order fact needed for barrier ordinal
matching, rather than assuming the desired chronology for the witness. -/
theorem LoopTrace.ordered_source_arrival_log {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final)
    (admission : checkFoundationProgram program=.ok ()) :
    ∃ log : List SourceIteration,
      SourceIterationTrace tripCount counter log ∧
      log.Pairwise (fun first second=>first.2 < second.2) ∧
      (∀ iteration∈log,index+1 ≤ iteration.2) ∧
      sourceArrivals final.events=sourceArrivals entry.events++
        log.flatMap (refillArrivalLog p thread tripCount producer) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    let instruction:=(refillDispatch counter tripCount producer snapshot.computed.final).instruction
    have bounds:=snapshot.source_arrival_clock admission
    refine ⟨[(counter,instruction)],.finish counter instruction exit,by simp,?_,?_⟩
    · intro iteration member
      have same:=List.mem_singleton.mp member
      subst iteration
      exact bounds.1
    · simpa [instruction] using snapshot.source_arrivals
  | @advance index counter entry snapshot again count final tail ih=>
    obtain ⟨log,tests,ordered,lower,events⟩:=ih
    let instruction:=(refillDispatch counter tripCount producer snapshot.computed.final).instruction
    have bounds:=snapshot.source_arrival_clock admission
    refine ⟨(counter,instruction)::log,.advance counter instruction again tests,?_,?_,?_⟩
    · apply List.Pairwise.cons _ ordered
      intro iteration member
      have tailLower:=lower iteration member
      exact Nat.lt_of_lt_of_le bounds.2 tailLower
    · intro iteration member
      rcases List.mem_cons.mp member with same | rest
      · subst iteration
        exact bounds.1
      · have tailLower:=lower iteration rest
        omega
    · rw [events,snapshot.source_arrivals]
      simp only [List.flatMap_cons,List.append_assoc]
      rfl

#print axioms refill_dispatch_instruction
#print axioms RefillData.source_instruction
#print axioms IterationSnapshot.source_arrival_clock
#print axioms LoopTrace.ordered_source_arrival_log
end HopperMatmulParam
