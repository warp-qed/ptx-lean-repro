import Kernels.HopperMatmul.WitnessRefillTransferProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev RefillPayload:=∀ role : Fin 2,Fin (roleElementCount role) → EncodedScalar

/-- Ordinary descriptor/data answers for the source's two refill calls.
These are candidate choices,not a new evaluator or a restriction on Pre. -/
def refillOracle (p : Params) (payload : RefillPayload) (tail : Oracle) : Oracle:=
  prefixTransferAnswers (aMap p) (payload 0)
    (prefixTransferAnswers (bMap p) (payload 1) tail)

theorem refill_oracle_map (p : Params) (payload : RefillPayload) (tail : Oracle) (role : Fin 2) :
    refillOracle p payload tail (1025*role.val)=.tensorMap2D (originalTensorMap p role):=by
  fin_cases role <;>
    norm_num [refillOracle,prefixTransferAnswers,roleElementCount,originalTensorMap]

theorem refill_oracle_element (p : Params) (payload : RefillPayload) (tail : Oracle)
    (role : Fin 2) (element : Fin (roleElementCount role)) :
    refillOracle p payload tail (1025*role.val+1+element.val)=
      .bytes (payload role element).size (payload role element).bytes:=by
  let bTail:=prefixTransferAnswers (bMap p) (payload 1) tail
  fin_cases role
  · have actual:=prefix_transfer_element (aMap p) (payload 0) bTail element
    simpa [refillOracle,bTail] using actual
  · have first:=prefix_transfer_tail (aMap p) (payload 0) bTail (1+element.val)
    have actual:=first.trans (prefix_transfer_element (bMap p) (payload 1) tail element)
    simpa [refillOracle,roleElementCount,bTail,←Nat.add_assoc] using actual

theorem refill_oracle_tail (p : Params) (payload : RefillPayload) (tail : Oracle) (query : Nat) :
    refillOracle p payload tail (1154+query)=tail query:=by
  let bTail:=prefixTransferAnswers (bMap p) (payload 1) tail
  have first:=prefix_transfer_tail (aMap p) (payload 0) bTail (roleElementCount 1+1+query)
  have second:=prefix_transfer_tail (bMap p) (payload 1) tail query
  simpa [refillOracle,roleElementCount,bTail,←Nat.add_assoc] using first.trans second

#print axioms refill_oracle_map
#print axioms refill_oracle_element
#print axioms refill_oracle_tail
end HopperMatmul.Witness
