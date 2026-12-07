import Kernels.HopperMatmulParam.WitnessComputeTraceProof
import Kernels.HopperMatmulParam.MapRegisterFrameProof
import Kernels.HopperMatmulParam.LoopResultRegistersProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Chosen ordinary-data stream for one actual iteration and its source
refill branch; the next iteration starts at the returned suffix. -/
def iterationOracle (p : Params) (counter : BitVec 32) (producer : Bool)
    (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ) (result : Fin 4 → ℝ)
    (payload : RefillPayload) (tail : Oracle) : Oracle:=
  computeOracle aValues bValues result (refillIterationOracle p counter producer payload tail)

def iterationQueryCount (p : Params) (counter : BitVec 32) (producer : Bool) : Nat:=
  14+refillQueryCount p counter producer

theorem iteration_oracle_tail (p : Params) (counter : BitVec 32) (producer : Bool)
    (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ) (result : Fin 4 → ℝ)
    (payload : RefillPayload) (tail : Oracle) (query : Nat) :
    iterationOracle p counter producer aValues bValues result payload tail
      (iterationQueryCount p counter producer+query)=tail query:=by
  unfold iterationOracle iterationQueryCount
  rw [Nat.add_assoc,compute_oracle_tail,refill_iteration_oracle_tail]

/-- Construct one entire source iteration under the original Pre. Real
compute,conditional original-map refill and the backedge use the SAME Oracle
and runState. All data/protocol provenance is retained in IterationSnapshot.
This is operational existence,not a proof of the global22 constraints. -/
theorem original_iteration_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (producer : Bool)
    (state : MachineState) (index : Nat)
    (reached : runState p profile initial thread O index=state) (pc : state.pc=24) (running : state.status=.running)
    (inputs : LoopInputs counter p.slices producer state) (before : counter.toNat<p.slices.toNat)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ) (accumulator result : Fin 4 → ℝ)
    (accumulators : ∀ element : Fin 4,state.registers (30+element.val)=some (.real .f32 (accumulator element)))
    (payload : RefillPayload) (two : ∀ role element,(payload role element).size=2) (tail : Oracle)
    (atQuery : ∀ offset,O (state.query+offset)=iterationOracle p counter producer aValues bValues result payload tail offset) :
    ∃ snapshot : IterationSnapshot p initial profile thread O index counter p.slices producer state,
      snapshot.computed.steps=19 ∧
      runState p profile initial thread O (index+snapshot.steps)=snapshot.final ∧
      snapshot.final.pc=(if loopFlag counter p.slices then 24 else 54) ∧ snapshot.final.status=.running ∧
      LoopInputs (nextCounter counter) p.slices producer snapshot.final ∧
      (∀ slot,snapshot.final.registers (stableRegister slot)=state.registers (stableRegister slot)) ∧
      snapshot.final.query=state.query+iterationQueryCount p counter producer ∧
      (∀ offset,O (snapshot.final.query+offset)=tail offset) ∧
      snapshot.computed.data.a.values=aValues ∧ (fun i=>(snapshot.computed.data.b i).2)=bValues ∧
      snapshot.computed.data.accumulator=accumulator ∧ snapshot.computed.data.result=result ∧
      (∀ element : Fin 4,snapshot.final.registers (30+element.val)=some (.real .f32 (result element))):=by
  let suffix:=refillIterationOracle p counter producer payload tail
  have atCompute (offset : Nat) : O (state.query+offset)=computeOracle aValues bValues result suffix offset:=atQuery offset
  have waitAnswer : O state.query=.scalar (.predicate true):=by
    simpa only [Nat.add_zero,compute_oracle_wait] using atCompute 0
  have aAnswers : ∀ i : Fin 8,O (state.query+1+i.val)=.scalar (.real .f16 (aValues i)):=by
    intro i
    simpa only [←Nat.add_assoc,compute_oracle_a] using atCompute (1+i.val)
  have bAnswers : ∀ i : Fin 1,O (state.query+9+i.val)=.scalar (.real .f16 (bValues i)):=by
    intro i
    have unique : i=0:=Subsingleton.elim _ _
    subst i
    simpa only [Fin.val_zero,Nat.add_zero,compute_oracle_b] using atCompute 9
  have dAnswers : ∀ i : Fin 4,O (state.query+10+i.val)=.scalar (.real .f32 (result i)):=by
    intro i
    simpa only [←Nat.add_assoc,compute_oracle_result] using atCompute (10+i.val)
  obtain ⟨computed,polls,computeSteps,executed,computePC,computeRunning,computeQuery,aValue,bValue,cValue,dValue,accumulate⟩:=
    actual_compute_forward p profile initial thread O counter state index aValues bValues accumulator result
      reached pc running inputs.counterValue accumulators waitAnswer aAnswers bAnswers dAnswers
  have computeRun:=snapshot_compute_run profile computed index reached pc running inputs.counterValue
  obtain ⟨computeInputs,barrier,computeStable⟩:=snapshot_loop_inputs computed inputs
  have computeMaps : ∀ role : Fin 2,computed.final.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))):=
    fun role=>(computed.map_register role).trans (mapRegisters role)
  have computeAnswers : ∀ offset,O (computed.final.query+offset)=suffix offset:=by
    intro offset
    rw [computeQuery,Nat.add_assoc]
    exact (atCompute _).trans (compute_oracle_tail aValues bValues result suffix offset)
  obtain ⟨refilled,refillRun,refillData,refillPC,refillRunning,refillRegisters,refillInstruction,refillQuery,refillAnswers⟩:=
    original_refill_iteration_exists p profile initial a b pre thread O counter producer computed.final
      (index+computed.steps) computeRun.finalRun computePC computeRunning computeInputs before
      computeMaps computed.tma_pointer_register barrier payload two tail computeAnswers
  obtain ⟨refillInputs,refillStable⟩:=refill_loop_inputs counter p.slices producer computed.final refilled
    computeInputs refillRegisters
  have backRun:=run_loop_backedge p initial profile thread O counter p.slices refilled
    (index+computed.steps+refillTotalSteps counter p.slices producer)
    refillInputs.counterValue refillInputs.tripValue refillRun refillPC refillRunning
  have frame:=loop_backedge_frame counter p.slices refilled refillPC
  obtain ⟨backInputs,backStable⟩:=backedge_loop_inputs counter p.slices producer refilled refillInputs
  let snapshot : IterationSnapshot p initial profile thread O index counter p.slices producer state:=
    ⟨computed,computeRun,refilled,refillData,refillRun,refillPC,refillRunning,refillRegisters⟩
  have finalQuery : snapshot.final.query=state.query+iterationQueryCount p counter producer:=by
    change (loopBackedge counter p.slices refilled).query=_
    rw [frame.2.2.1,refillQuery,computeQuery]
    simp only [iterationQueryCount,Nat.add_assoc]
  refine ⟨snapshot,computeSteps,?_,frame.1,frame.2.1.trans refillRunning,backInputs,?_,finalQuery,?_,aValue,bValue,cValue,dValue,?_⟩
  · simpa only [IterationSnapshot.steps,IterationSnapshot.final,snapshot,Nat.add_assoc] using backRun
  · intro slot
    exact (backStable slot).trans ((refillStable slot).trans (computeStable slot))
  · intro offset
    rw [finalQuery,Nat.add_assoc]
    exact (atQuery _).trans (iteration_oracle_tail p counter producer aValues bValues result payload tail offset)
  · intro element
    exact (snapshot.final_accumulators element).trans (congrArg (fun value : Fin 4 → ℝ=>some (Scalar.real .f32 (value element))) dValue)

#print axioms iteration_oracle_tail
#print axioms original_iteration_exists
end HopperMatmulParam.Witness
