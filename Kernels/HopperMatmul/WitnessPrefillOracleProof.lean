import Kernels.HopperMatmul.WitnessInitialTmaProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Concatenate a chosen descriptor answer and its finite element answers
with the remaining constructive Oracle. This supplies witness data only;
it is not a replacement for the common load or TMA semantics. -/
def prefixTransferAnswers {n : Nat} (map : TensorMap2D)
    (payload : Fin n → EncodedScalar) (tail : Oracle) : Oracle:=fun query=>
  if zero : query=0 then .tensorMap2D map
  else if inside : query≤n then
    let element : Fin n:=⟨query-1,by omega⟩
    .bytes (payload element).size (payload element).bytes
  else tail (query-(n+1))

theorem prefix_transfer_map {n : Nat} (map : TensorMap2D)
    (payload : Fin n → EncodedScalar) (tail : Oracle) :
    prefixTransferAnswers map payload tail 0=.tensorMap2D map:=by
  simp [prefixTransferAnswers]

theorem prefix_transfer_element {n : Nat} (map : TensorMap2D)
    (payload : Fin n → EncodedScalar) (tail : Oracle) (element : Fin n) :
    prefixTransferAnswers map payload tail (1+element.val)=
      .bytes (payload element).size (payload element).bytes:=by
  have nonzero : 1+element.val≠0:=by omega
  have within : 1+element.val≤n:=by omega
  have same : (⟨1+element.val-1,by omega⟩ : Fin n)=element:=by
    apply Fin.ext
    change 1+element.val-1=element.val
    omega
  simpa only [prefixTransferAnswers,dite_eq_right nonzero,dite_eq_left within] using
    congrArg (fun index : Fin n=>OracleValue.bytes (payload index).size (payload index).bytes) same

theorem prefix_transfer_tail {n : Nat} (map : TensorMap2D)
    (payload : Fin n → EncodedScalar) (tail : Oracle) (query : Nat) :
    prefixTransferAnswers map payload tail (n+1+query)=tail query:=by
  have nonzero : n+1+query≠0:=by omega
  have outside : ¬n+1+query≤n:=by omega
  simp [prefixTransferAnswers,nonzero,outside]

abbrev PrefillPayload:=∀ stage role : Fin 2,Fin (roleElementCount role) → EncodedScalar

/-- Four ORIGINAL source prefill calls: A0,B0,A1,B1. Entry parameters occupy
no Oracle slots. Query positions are 0,1025,1154,2179; the loop suffix starts
at2308. Matrices and element payloads are supplied by later witness bindings. -/
def prefillOracle (p : Params) (payload : PrefillPayload) (tail : Oracle) : Oracle:=
  prefixTransferAnswers (aMap p) (payload 0 0)
    (prefixTransferAnswers (bMap p) (payload 0 1)
      (prefixTransferAnswers (aMap p) (payload 1 0)
        (prefixTransferAnswers (bMap p) (payload 1 1) tail)))

def prefillMapQuery (stage role : Fin 2) : Nat:=1154*stage.val+1025*role.val

theorem prefill_oracle_map (p : Params) (payload : PrefillPayload) (tail : Oracle)
    (stage role : Fin 2) :
    prefillOracle p payload tail (prefillMapQuery stage role)=.tensorMap2D (originalTensorMap p role):=by
  fin_cases stage <;> fin_cases role <;>
    norm_num [prefillOracle,prefillMapQuery,prefixTransferAnswers,roleElementCount,originalTensorMap]

theorem prefill_oracle_element (p : Params) (payload : PrefillPayload) (tail : Oracle)
    (stage role : Fin 2) (element : Fin (roleElementCount role)) :
    prefillOracle p payload tail (prefillMapQuery stage role+1+element.val)=
      .bytes (payload stage role element).size (payload stage role element).bytes:=by
  let b1:=prefixTransferAnswers (bMap p) (payload 1 1) tail
  let a1:=prefixTransferAnswers (aMap p) (payload 1 0) b1
  let b0:=prefixTransferAnswers (bMap p) (payload 0 1) a1
  fin_cases stage <;> fin_cases role
  · have actual:=prefix_transfer_element (aMap p) (payload 0 0) b0 element
    simpa [prefillOracle,prefillMapQuery,b0,a1,b1] using actual
  · have first:=prefix_transfer_tail (aMap p) (payload 0 0) b0 (1+element.val)
    have actual:=first.trans (prefix_transfer_element (bMap p) (payload 0 1) a1 element)
    simpa [prefillOracle,prefillMapQuery,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual
  · have first:=prefix_transfer_tail (aMap p) (payload 0 0) b0
      (roleElementCount 1+1+(1+element.val))
    have second:=prefix_transfer_tail (bMap p) (payload 0 1) a1 (1+element.val)
    have actual:=first.trans (second.trans (prefix_transfer_element (aMap p) (payload 1 0) b1 element))
    simpa [prefillOracle,prefillMapQuery,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual
  · have first:=prefix_transfer_tail (aMap p) (payload 0 0) b0
      (roleElementCount 1+1+(roleElementCount 0+1+(1+element.val)))
    have second:=prefix_transfer_tail (bMap p) (payload 0 1) a1
      (roleElementCount 0+1+(1+element.val))
    have third:=prefix_transfer_tail (aMap p) (payload 1 0) b1 (1+element.val)
    have actual:=first.trans (second.trans (third.trans
      (prefix_transfer_element (bMap p) (payload 1 1) tail element)))
    simpa [prefillOracle,prefillMapQuery,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual

theorem prefill_oracle_tail (p : Params) (payload : PrefillPayload) (tail : Oracle) (query : Nat) :
    prefillOracle p payload tail (2308+query)=tail query:=by
  let b1:=prefixTransferAnswers (bMap p) (payload 1 1) tail
  let a1:=prefixTransferAnswers (aMap p) (payload 1 0) b1
  let b0:=prefixTransferAnswers (bMap p) (payload 0 1) a1
  have first:=prefix_transfer_tail (aMap p) (payload 0 0) b0
    (roleElementCount 1+1+(roleElementCount 0+1+(roleElementCount 1+1+query)))
  have second:=prefix_transfer_tail (bMap p) (payload 0 1) a1
    (roleElementCount 0+1+(roleElementCount 1+1+query))
  have third:=prefix_transfer_tail (aMap p) (payload 1 0) b1 (roleElementCount 1+1+query)
  have fourth:=prefix_transfer_tail (bMap p) (payload 1 1) tail query
  have actual:=first.trans (second.trans (third.trans fourth))
  simpa [prefillOracle,roleElementCount,b0,a1,b1,←Nat.add_assoc] using actual

#print axioms prefix_transfer_map
#print axioms prefix_transfer_element
#print axioms prefix_transfer_tail
#print axioms prefill_oracle_map
#print axioms prefill_oracle_element
#print axioms prefill_oracle_tail
end HopperMatmul.Witness
