import Kernels.HopperMatmulParam.WitnessIterationProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Ordinary data choices for the constructive source loop. The full graph
must still satisfy memory and matrix protocols; this is not a model axiom. -/
structure LoopAnswers where
  a : Nat → Fin 8 → ℝ
  b : Nat → Fin 1 → ℝ
  result : Nat → Fin 4 → ℝ
  payload : Nat → RefillPayload

/-- A finite source-aligned answer stream. The recursion budget will be
proved equal to the actual remaining slice count,never a fixed test size. -/
def loopOracle (p : Params) (producer : Bool) (answers : LoopAnswers) (tail : Oracle) :
    Nat → BitVec 32 → Oracle
  | 0,_=>tail
  | remaining+1,counter=>
    iterationOracle p counter producer (answers.a counter.toNat) (answers.b counter.toNat)
      (answers.result counter.toNat) (answers.payload counter.toNat)
      (loopOracle p producer answers tail remaining (nextCounter counter))

def loopQueryCount (p : Params) (producer : Bool) : Nat → BitVec 32 → Nat
  | 0,_=>0
  | remaining+1,counter=>iterationQueryCount p counter producer+
    loopQueryCount p producer remaining (nextCounter counter)

theorem loop_oracle_tail (p : Params) (producer : Bool) (answers : LoopAnswers)
    (tail : Oracle) (remaining : Nat) :
    ∀ counter query,loopOracle p producer answers tail remaining counter
      (loopQueryCount p producer remaining counter+query)=tail query:=by
  induction remaining with
  | zero=>intro counter query;simp only [loopOracle,loopQueryCount,Nat.zero_add]
  | succ remaining ih=>
    intro counter query
    simp only [loopOracle,loopQueryCount,Nat.add_assoc,iteration_oracle_tail]
    exact ih (nextCounter counter) query

#print axioms loop_oracle_tail
end HopperMatmulParam.Witness
