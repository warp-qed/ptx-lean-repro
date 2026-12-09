import Kernels.AmpereTiledMatmul.WitnessParameterProof
import Common.Proof.Observation.ObservedPrefixEventRules

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Locate the constructed real source MMA in the SAME whole-kernel observed
execution, independently of any consistency/matching certificate. -/
theorem actual_slice_mma_event (p : Params) (profile : MachineProfile) (c : ActiveInput p)
    (slice : Fin (p.k.toNat/16)) :
    let e:=observed p profile c.initial c.a c.b c.pre
    let accumulator:=partialProduct p c.initial c.a c.b c.pre c.thread c.active slice.val
    let data:=sliceMmaData p c slice accumulator
    ∃ (published input output : MachineState) (id : Nat),
      input=loadedMatrices p c slice published ∧
      runState p profile c.thread (e.execution.oracle c.thread) (84+15*slice.val)=input ∧
      runState p profile c.thread (e.execution.oracle c.thread) (85+15*slice.val)=output ∧
      data.valid input output (geometry p) c.thread (e.execution.oracle c.thread) mmaInstruction ∧
      input.pc=84 ∧ input.instruction=85+15*slice.val ∧
      ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
        (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
        (e.toGraph rf co sc).mma16816? id=some
          (⟨(geometry p).threadId c.thread,85+15*slice.val,0,0⟩,data.record input mmaInstruction) := by
  dsimp only
  let e:=observed p profile c.initial c.a c.b c.pre
  let accumulator:=partialProduct p c.initial c.a c.b c.pre c.thread c.active slice.val
  let data:=sliceMmaData p c slice accumulator
  have contextEq : (⟨c.initial,c.a,c.b,c.pre,c.thread,c.active⟩ : ActiveInput p)=c:=by cases c;rfl
  have oracleEq : e.execution.oracle c.thread=chosenOracle p c defaultTail:=by
    simp only [e,observed,execution,c.active,↓reduceDIte,contextEq]
  have steps : e.execution.steps c.thread=96+15*(p.k.toNat/16):=by
    change (if tileInactive p c.thread p.m p.n then 21 else 96+15*(p.k.toNat/16))=_
    rw [c.active]
    rfl
  obtain ⟨state,runBoundary,boundary⟩:=actual_k_history p profile c defaultTail slice.val (Nat.le_of_lt slice.isLt)
  obtain ⟨published,runPublished,publishedPC,publishedStatus,publishedQuery,publishedClock,publishedRegs,_⟩:=
    actual_slice_publication p profile c defaultTail slice (75+15*slice.val) state accumulator
      runBoundary boundary.pc boundary.status boundary.query boundary.registers
  obtain ⟨runLoaded,loadedPC,loadedStatus,loadedQuery,loadedClock,loadedRegs⟩:=
    actual_matrix_prefix p profile c defaultTail slice (75+15*slice.val+7) published
      (counterAt 0 slice.val) accumulator runPublished publishedPC publishedStatus publishedQuery publishedRegs
  let input:=loadedMatrices p c slice published
  let output:=data.next input (geometry p) c.thread mmaInstruction
  have inputClock : input.instruction=85+15*slice.val:=by
    change input.instruction=published.instruction+2 at loadedClock
    have startClock:=boundary.clock
    omega
  have inputRun : runState p profile c.thread (chosenOracle p c defaultTail) (84+15*slice.val)=input:=by
    have time : 75+15*slice.val+7+2=84+15*slice.val:=by omega
    simpa only [time] using runLoaded
  have valid : data.valid input output (geometry p) c.thread (chosenOracle p c defaultTail) mmaInstruction:=
    slice_mma_data_valid p c defaultTail slice published accumulator loadedQuery loadedRegs.accumulators
  have eval:=eval_slice_mma p c defaultTail slice published accumulator loadedQuery loadedRegs.accumulators
  have outputRun : runState p profile c.thread (chosenOracle p c defaultTail) (85+15*slice.val)=output:=by
    have step:=MachineState.run_step_of_eval program (geometry p) c.thread profile (memory p)
      (chosenOracle p c defaultTail) (84+15*slice.val) input output (.mma16816 mmaInstruction)
      inputRun loadedStatus (by rw [loadedPC];exact mma_source_fetch) eval
    have time : 84+15*slice.val+1=85+15*slice.val:=by omega
    simpa only [time] using step
  have inputRunActual : runState p profile c.thread (e.execution.oracle c.thread) (84+15*slice.val)=input:=by
    rw [oracleEq];exact inputRun
  have outputRunActual : runState p profile c.thread (e.execution.oracle c.thread) (85+15*slice.val)=output:=by
    rw [oracleEq];exact outputRun
  have validActual : data.valid input output (geometry p) c.thread (e.execution.oracle c.thread) mmaInstruction:=by
    rw [oracleEq];exact valid
  let event : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId c.thread,input.instruction,0,0⟩,.mma16816 (data.record input mmaInstruction)⟩
  have member : event∈output.events:=by
    change event∈(data.next input (geometry p) c.thread mmaInstruction).events
    rw [data.emitted_event]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have bound : 85+15*slice.val≤e.execution.steps c.thread:=by
    rw [steps]
    have before:=slice.isLt
    omega
  obtain ⟨id,actual⟩:=observed_event_of_prefix e
    (kernel_admitted p profile c.initial c.a c.b c.pre) c.thread (85+15*slice.val)
    bound output outputRunActual event member
  refine ⟨published,input,output,id,rfl,inputRunActual,outputRunActual,validActual,loadedPC,inputClock,?_⟩
  intro rf co sc
  have here:=actual rf co sc
  change (e.toGraph rf co sc).mma16816? id=some
    (⟨(geometry p).threadId c.thread,85+15*slice.val,0,0⟩,data.record input mmaInstruction)
  simp only [ExecutionGraph.mma16816?,here,event,inputClock]

#print axioms actual_slice_mma_event
end AmpereTiledMatmul.Witness
