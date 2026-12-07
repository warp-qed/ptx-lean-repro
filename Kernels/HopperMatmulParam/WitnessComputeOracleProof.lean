import Kernels.HopperMatmulParam.WitnessWgmmaIssueProof
import Kernels.HopperMatmulParam.WitnessLoopEntryProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Witness answers for one actual source compute: successful poll,8 A reads,
1 B read,4 result answers. All14 are ordinary external answers; entry ld.param
continues to consume none. The suffix is reserved for refill/next iteration. -/
def computeOracle (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) : Oracle:=fun query=>
  if zero : query=0 then .scalar (.predicate true)
  else if aSpan : query≤8 then
    .scalar (.real .f16 (aValues ⟨query-1,by omega⟩))
  else if atB : query=9 then .scalar (.real .f16 (bValues 0))
  else if dSpan : query<14 then
    .scalar (.real .f32 (result ⟨query-10,by omega⟩))
  else tail (query-14)

theorem compute_oracle_wait (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) :
    computeOracle aValues bValues result tail 0=.scalar (.predicate true):=by
  simp [computeOracle]

theorem compute_oracle_a (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) (element : Fin 8) :
    computeOracle aValues bValues result tail (1+element.val)=.scalar (.real .f16 (aValues element)):=by
  have nonzero : 1+element.val≠0:=by omega
  have within : 1+element.val≤8:=by omega
  have same : (⟨1+element.val-1,by omega⟩ : Fin 8)=element:=by
    apply Fin.ext
    change 1+element.val-1=element.val
    omega
  simpa only [computeOracle,dite_eq_right nonzero,dite_eq_left within] using
    congrArg (fun index : Fin 8=>OracleValue.scalar (.real .f16 (aValues index))) same

theorem compute_oracle_b (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) :
    computeOracle aValues bValues result tail 9=.scalar (.real .f16 (bValues 0)):=by
  norm_num [computeOracle]

theorem compute_oracle_result (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) (element : Fin 4) :
    computeOracle aValues bValues result tail (10+element.val)=.scalar (.real .f32 (result element)):=by
  have nonzero : 10+element.val≠0:=by omega
  have notA : ¬10+element.val≤8:=by omega
  have notB : 10+element.val≠9:=by omega
  have within : 10+element.val<14:=by omega
  have same : (⟨10+element.val-10,by omega⟩ : Fin 4)=element:=by
    apply Fin.ext
    change 10+element.val-10=element.val
    omega
  simpa only [computeOracle,dite_eq_right nonzero,dite_eq_right notA,
    dite_eq_right notB,dite_eq_left within] using
    congrArg (fun index : Fin 4=>OracleValue.scalar (.real .f32 (result index))) same

theorem compute_oracle_tail (aValues : Fin 8 → ℝ) (bValues : Fin 1 → ℝ)
    (result : Fin 4 → ℝ) (tail : Oracle) (query : Nat) :
    computeOracle aValues bValues result tail (14+query)=tail query:=by
  have nonzero : 14+query≠0:=by omega
  have notA : ¬14+query≤8:=by omega
  have notB : 14+query≠9:=by omega
  have outside : ¬14+query<14:=by omega
  simp [computeOracle,nonzero,notA,notB,outside]

/-- The source initialization reaches exactly this ordinary-data suffix in
either source role. No parameter answers are reserved in the stream. -/
theorem prefill_thread_oracle_tail (p : Params) (thread : ThreadCoord (geometry p))
    (payload : PrefillPayload) (tail : Oracle) (query : Nat) :
    prefillThreadOracle p thread payload tail ((if producerFlag p thread then 2304 else 0)+query)=tail query:=by
  cases producer : producerFlag p thread
  · simp [prefillThreadOracle,producer]
  · simpa only [prefillThreadOracle,producer,↓reduceIte] using prefill_oracle_tail payload tail query

#print axioms compute_oracle_wait
#print axioms compute_oracle_a
#print axioms compute_oracle_b
#print axioms compute_oracle_result
#print axioms compute_oracle_tail
#print axioms prefill_thread_oracle_tail
end HopperMatmulParam.Witness
