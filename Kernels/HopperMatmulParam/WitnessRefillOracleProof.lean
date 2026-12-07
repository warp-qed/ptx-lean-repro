import Kernels.HopperMatmulParam.WitnessRefillTransferProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
abbrev RefillPayload:=∀ role : Fin 2,Fin (roleElementCount role) → EncodedScalar

def refillOracle (payload : RefillPayload) (tail : Oracle) : Oracle :=
  prefixTransferAnswers (payload 0) (prefixTransferAnswers (payload 1) tail)

theorem refill_oracle_element (payload : RefillPayload) (tail : Oracle)
    (role : Fin 2) (element : Fin (roleElementCount role)) :
    refillOracle payload tail (1024*role.val+element.val)=
      .bytes (payload role element).size (payload role element).bytes := by
  let bTail:=prefixTransferAnswers (payload 1) tail
  fin_cases role
  · simpa [refillOracle,bTail] using prefix_transfer_element (payload 0) bTail element
  · have actual:=(prefix_transfer_tail (payload 0) bTail element.val).trans
      (prefix_transfer_element (payload 1) tail element)
    simpa [refillOracle,roleElementCount,bTail,←Nat.add_assoc] using actual

theorem refill_oracle_tail (payload : RefillPayload) (tail : Oracle) (query : Nat) :
    refillOracle payload tail (1152+query)=tail query := by
  let bTail:=prefixTransferAnswers (payload 1) tail
  have actual:=(prefix_transfer_tail (payload 0) bTail (roleElementCount 1+query)).trans
    (prefix_transfer_tail (payload 1) tail query)
  simpa [refillOracle,roleElementCount,bTail,←Nat.add_assoc] using actual

#print axioms refill_oracle_element
#print axioms refill_oracle_tail
end HopperMatmulParam.Witness
