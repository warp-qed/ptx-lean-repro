import Kernels.HopperMatmulParam.WitnessRefillPairProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Follow the actual source refill condition,without reserving descriptor
or data queries on the source branches that do not execute a refill. -/
def refillIterationOracle (p : Params) (counter : BitVec 32) (producer : Bool)
    (payload : RefillPayload) (tail : Oracle) : Oracle:=
  if refillFlag counter p.slices && producer then refillOracle payload tail else tail

def refillQueryCount (p : Params) (counter : BitVec 32) (producer : Bool) : Nat:=
  if refillFlag counter p.slices && producer then 1152 else 0

theorem refill_iteration_oracle_tail (p : Params) (counter : BitVec 32) (producer : Bool)
    (payload : RefillPayload) (tail : Oracle) (query : Nat) :
    refillIterationOracle p counter producer payload tail (refillQueryCount p counter producer+query)=tail query:=by
  cases active : refillFlag counter p.slices && producer
  · simp [refillIterationOracle,refillQueryCount,active]
  · simpa only [refillIterationOracle,refillQueryCount,active,↓reduceIte] using refill_oracle_tail payload tail query

/-- Construct the entire conditional source refill,including real t+2
arithmetic,range/producer branches and both original-map transfers when
active. The original Pre bound rules out wrap; no fixed trip count is used. -/
theorem original_refill_iteration_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (producer : Bool)
    (state : MachineState) (index : Nat)
    (reached : runState p profile initial thread O index=state) (pc : state.pc=43) (running : state.status=.running)
    (inputs : LoopInputs counter p.slices producer state) (before : counter.toNat<p.slices.toNat)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (destinationRegisters : ∀ role : Fin 2,state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)))
    (barrier : state.registers 13=some (.bits 32 (barrierWord counter)))
    (payload : RefillPayload) (two : ∀ role element,(payload role element).size=2) (tail : Oracle)
    (atQuery : ∀ offset,O (state.query+offset)=refillIterationOracle p counter producer payload tail offset) :
    ∃ final,
      runState p profile initial thread O (index+refillTotalSteps counter p.slices producer)=final ∧
      RefillData p initial thread O counter p.slices producer state final ∧
      final.pc=51 ∧ final.status=.running ∧
      final.registers=(refillDispatch counter p.slices producer state).registers ∧
      final.instruction=state.instruction+refillTotalSteps counter p.slices producer ∧
      final.query=state.query+refillQueryCount p counter producer ∧
      ∀ offset,O (final.query+offset)=tail offset:=by
  let dispatched:=refillDispatch counter p.slices producer state
  have dispatchRun:=run_refill_dispatch p initial profile thread O counter p.slices producer state index
    inputs.counterValue inputs.tripValue inputs.producerValue reached pc running
  have frame:=refill_dispatch_frame counter p.slices producer state pc
  by_cases active : (refillFlag counter p.slices && producer)=true
  · have flag : refillFlag counter p.slices=true:=by
      cases actual : refillFlag counter p.slices <;> simp_all
    have range:=pre_slice_bound p initial a b pre
    have bound : counter.toNat+2<p.slices.toNat:=
      (refill_continues_nat counter p.slices range before).mp flag
    let slice : Fin p.slices.toNat:=⟨counter.toNat+2,bound⟩
    have mapRegisters' : ∀ role : Fin 2,dispatched.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))):=by
      intro role
      have h:=role.isLt
      exact (refill_dispatch_register_frame counter p.slices producer state (20+role.val)
        (show (20+role.val:Nat)≠2 by omega) (show (20+role.val:Nat)≠9 by omega)
        (show (20+role.val:Nat)≠10 by omega)).trans (mapRegisters role)
    have destinationRegisters' : ∀ role : Fin 2,dispatched.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)):=
      fun role=>(refill_dispatch_pointer_register counter p.slices producer state role).trans (destinationRegisters role)
    have barrier' : dispatched.registers 13=some (.bits 32 (barrierWord counter)):=
      (refill_dispatch_register_frame counter p.slices producer state 13 (by decide) (by decide) (by decide)).trans barrier
    have xRegister : dispatched.registers 10=some (.bits 32 (BitVec.ofNat 32 (16*slice.val))):=by
      have hx:=active_refill_x_register counter p.slices producer state active
      rw [refill_x_word counter p.slices range before] at hx
      exact hx
    have dispatchPC : dispatched.pc=48:=by simpa only [active,↓reduceIte] using frame.1
    have dispatchRunning : dispatched.status=.running:=frame.2.1.trans running
    have dispatchQuery : dispatched.query=state.query:=frame.2.2.1
    have queryAnswers : ∀ offset,O (dispatched.query+offset)=refillOracle payload tail offset:=by
      intro offset
      rw [dispatchQuery]
      simpa only [refillIterationOracle,active,↓reduceIte] using atQuery offset
    obtain ⟨aState,final,dataA,dataB,executed,finalPC,finalRunning,registers,query,instruction⟩:=
      original_refill_pair_exists p profile initial a b pre thread O counter slice dispatched
        (index+refillSteps counter p.slices producer) dispatchRun dispatchPC dispatchRunning
        mapRegisters' xRegister destinationRegisters' barrier' payload two tail queryAnswers
    have finalQuery : final.query=state.query+refillQueryCount p counter producer:=by
      rw [query,dispatchQuery]
      simp only [refillQueryCount,active,↓reduceIte]
    refine ⟨final,?_,Or.inl ⟨active,_,aState,rfl,dataA,dataB⟩,finalPC,finalRunning,registers,?_,finalQuery,?_⟩
    · simpa only [refillTotalSteps,active,↓reduceIte,Nat.add_assoc] using executed
    · rw [instruction,frame.2.2.2]
      simp only [refillTotalSteps,active,↓reduceIte,Nat.add_assoc]
    · intro offset
      rw [finalQuery,Nat.add_assoc]
      exact (atQuery _).trans (refill_iteration_oracle_tail p counter producer payload tail offset)
  · have inactive : (refillFlag counter p.slices && producer)=false:=Bool.eq_false_iff.mpr active
    have finalQuery : dispatched.query=state.query+refillQueryCount p counter producer:=by
      simpa only [refillQueryCount,inactive,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using frame.2.2.1
    refine ⟨dispatched,?_,Or.inr ⟨inactive,rfl⟩,?_,frame.2.1.trans running,rfl,?_,finalQuery,?_⟩
    · simpa only [refillTotalSteps,inactive,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using dispatchRun
    · simpa only [inactive,Bool.false_eq_true,↓reduceIte] using frame.1
    · simpa only [refillTotalSteps,inactive,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using frame.2.2.2
    · intro offset
      rw [finalQuery,Nat.add_assoc]
      exact (atQuery _).trans (refill_iteration_oracle_tail p counter producer payload tail offset)

#print axioms refill_iteration_oracle_tail
#print axioms original_refill_iteration_exists
end HopperMatmulParam.Witness
