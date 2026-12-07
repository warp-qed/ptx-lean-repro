import Kernels.HopperMatmulParam.WitnessInitialTmaProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Only ordinary matrix data appears in this existence witness stream.
The real immutable descriptor reads consume no Oracle slot. -/
def prefixTransferAnswers {n : Nat} (payload : Fin n → EncodedScalar) (tail : Oracle) : Oracle :=
  fun query=>if inside : query<n then
    .bytes (payload ⟨query,inside⟩).size (payload ⟨query,inside⟩).bytes else tail (query-n)

theorem prefix_transfer_element {n : Nat} (payload : Fin n → EncodedScalar)
    (tail : Oracle) (element : Fin n) :
    prefixTransferAnswers payload tail element.val=.bytes (payload element).size (payload element).bytes := by
  simp only [prefixTransferAnswers,dite_eq_left element.isLt]

theorem prefix_transfer_tail {n : Nat} (payload : Fin n → EncodedScalar) (tail : Oracle) (query : Nat) :
    prefixTransferAnswers payload tail (n+query)=tail query := by
  have outside : ¬n+query<n := by omega
  simp [prefixTransferAnswers,outside]

abbrev PrefillPayload:=∀ stage role : Fin 2,Fin (roleElementCount role) → EncodedScalar

def prefillOracle (payload : PrefillPayload) (tail : Oracle) : Oracle :=
  prefixTransferAnswers (payload 0 0) (prefixTransferAnswers (payload 0 1)
    (prefixTransferAnswers (payload 1 0) (prefixTransferAnswers (payload 1 1) tail)))

def prefillDataQuery (stage role : Fin 2) : Nat:=1152*stage.val+1024*role.val

theorem prefill_oracle_element (payload : PrefillPayload) (tail : Oracle)
    (stage role : Fin 2) (element : Fin (roleElementCount role)) :
    prefillOracle payload tail (prefillDataQuery stage role+element.val)=
      .bytes (payload stage role element).size (payload stage role element).bytes := by
  let b1:=prefixTransferAnswers (payload 1 1) tail
  let a1:=prefixTransferAnswers (payload 1 0) b1
  let b0:=prefixTransferAnswers (payload 0 1) a1
  fin_cases stage <;> fin_cases role
  · simpa [prefillOracle,prefillDataQuery,b0,a1,b1] using
      prefix_transfer_element (payload 0 0) b0 element
  · have actual:=(prefix_transfer_tail (payload 0 0) b0 element.val).trans
      (prefix_transfer_element (payload 0 1) a1 element)
    simpa [prefillOracle,prefillDataQuery,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual
  · have actual:=(prefix_transfer_tail (payload 0 0) b0 (roleElementCount 1+element.val)).trans
      ((prefix_transfer_tail (payload 0 1) a1 element.val).trans
        (prefix_transfer_element (payload 1 0) b1 element))
    simpa [prefillOracle,prefillDataQuery,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual
  · have actual:=(prefix_transfer_tail (payload 0 0) b0 (roleElementCount 1+(roleElementCount 0+element.val))).trans
      ((prefix_transfer_tail (payload 0 1) a1 (roleElementCount 0+element.val)).trans
        ((prefix_transfer_tail (payload 1 0) b1 element.val).trans
          (prefix_transfer_element (payload 1 1) tail element)))
    simpa [prefillOracle,prefillDataQuery,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual

theorem prefill_oracle_tail (payload : PrefillPayload) (tail : Oracle) (query : Nat) :
    prefillOracle payload tail (2304+query)=tail query := by
  let b1:=prefixTransferAnswers (payload 1 1) tail
  let a1:=prefixTransferAnswers (payload 1 0) b1
  let b0:=prefixTransferAnswers (payload 0 1) a1
  have actual:=(prefix_transfer_tail (payload 0 0) b0
    (roleElementCount 1+(roleElementCount 0+(roleElementCount 1+query)))).trans
      ((prefix_transfer_tail (payload 0 1) a1 (roleElementCount 0+(roleElementCount 1+query))).trans
        ((prefix_transfer_tail (payload 1 0) b1 (roleElementCount 1+query)).trans
          (prefix_transfer_tail (payload 1 1) tail query)))
  simpa [prefillOracle,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual

#print axioms prefill_oracle_element
#print axioms prefill_oracle_tail
end HopperMatmulParam.Witness
