import Kernels.HopperMatmulParam.WitnessSelectedTrace
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Construct all remaining actual source iterations for any original
admissible trip count. The recursion budget equals the true remaining slice
count; the source's bitvector arithmetic and branches determine every step.
The result is a real LoopTrace without any Complete premise. Global protocol,
read visibility and numerical consistency are separate remaining obligations. -/
theorem selected_loop_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (producer : Bool)
    (answers : LoopAnswers) (two : ∀ slice role element,(answers.payload slice role element).size=2)
    (tail : Oracle) :
    ∀ (remaining : Nat) (counter : BitVec 32) (state : MachineState) (index : Nat) (accumulator : Fin 4 → ℝ),
      0<remaining → counter.toNat+remaining=p.slices.toNat →
      LoopInputs counter p.slices producer state →
      (∀ role : Fin 2,state.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))) →
      (∀ element : Fin 4,state.registers (30+element.val)=some (.real .f32 (accumulator element))) →
      runState p profile initial thread O index=state → state.pc=24 → state.status=.running →
      (∀ offset,O (state.query+offset)=loopOracle p producer answers tail remaining counter offset) →
      ∃ count final,runState p profile initial thread O (index+count)=final ∧
        SelectedLoopTrace p initial profile thread O answers p.slices producer index counter state count final ∧
        final.pc=54 ∧ final.status=.running ∧
        (∀ slot,final.registers (stableRegister slot)=state.registers (stableRegister slot)) ∧
        final.query=state.query+loopQueryCount p producer remaining counter ∧
        (∀ offset,O (final.query+offset)=tail offset) ∧
        (∀ element : Fin 4,final.registers (30+element.val)=
          some (.real .f32 (answers.result (p.slices.toNat-1) element))):=by
  intro remaining
  induction remaining with
  | zero=>
    intro counter state index accumulator positive
    omega
  | succ remaining ih=>
    intro counter state index accumulator positive remainingEq inputs maps accumulators reached pc running atQuery
    have before : counter.toNat<p.slices.toNat:=by omega
    have atIteration : ∀ offset,O (state.query+offset)=
        iterationOracle p counter producer (answers.a counter.toNat) (answers.b counter.toNat)
          (answers.result counter.toNat) (answers.payload counter.toNat)
          (loopOracle p producer answers tail remaining (nextCounter counter)) offset:=atQuery
    obtain ⟨snapshot,computeSteps,executed,nextPC,nextRunning,nextInputs,stable,query,suffix,
        aValue,bValue,cValue,dValue,results⟩:=
      original_iteration_exists p profile initial a b pre thread O counter producer state index
        reached pc running inputs before maps (answers.a counter.toNat) (answers.b counter.toNat)
        accumulator (answers.result counter.toNat) accumulators (answers.payload counter.toNat)
        (two counter.toNat) (loopOracle p producer answers tail remaining (nextCounter counter)) atIteration
    cases remaining with
    | zero=>
      have exit : loopFlag counter p.slices=false:=by
        apply Bool.eq_false_iff.mpr
        intro yes
        have less:=(loop_continues_nat counter p.slices before).mp yes
        omega
      have last : counter.toNat=p.slices.toNat-1:=by omega
      refine ⟨snapshot.steps,snapshot.final,executed,.finish snapshot maps computeSteps aValue bValue dValue exit,?_,nextRunning,stable,?_,suffix,?_⟩
      · simpa only [exit,Bool.false_eq_true,↓reduceIte] using nextPC
      · simpa only [loopQueryCount,Nat.add_zero] using query
      · intro element
        simpa only [last] using results element
    | succ rest=>
      have again : loopFlag counter p.slices=true:=
        (loop_continues_nat counter p.slices before).mpr (by omega)
      have continuePC : snapshot.final.pc=24:=by simpa only [again,↓reduceIte] using nextPC
      have nextNat:=(next_counter_nat counter p.slices before)
      have nextRemaining : (nextCounter counter).toNat+(rest+1)=p.slices.toNat:=by omega
      have nextMaps : ∀ role : Fin 2,snapshot.final.registers (20+role.val)=some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))):=
        fun role=>(snapshot.map_register role).trans (maps role)
      obtain ⟨count,final,tailRun,tailTrace,finalPC,finalRunning,finalStable,finalQuery,finalAnswers,finalRegisters⟩:=
        ih (nextCounter counter) snapshot.final (index+snapshot.steps) (answers.result counter.toNat)
          (by omega) nextRemaining nextInputs nextMaps results executed continuePC nextRunning suffix
      refine ⟨count+snapshot.steps,final,?_,.advance snapshot maps computeSteps aValue bValue dValue again tailTrace,finalPC,finalRunning,?_,?_,finalAnswers,finalRegisters⟩
      · have same : index+(count+snapshot.steps)=(index+snapshot.steps)+count:=by omega
        rw [same]
        exact tailRun
      · intro slot
        exact (finalStable slot).trans (stable slot)
      · rw [finalQuery,query]
        simp only [loopQueryCount,Nat.add_assoc]

#print axioms selected_loop_exists
end HopperMatmulParam.Witness
