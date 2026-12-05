import Kernels.HopperMatmul.DescriptorBootstrapTransferProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Only descriptor answers remain for both OOB second-stage copies. -/
def lastDescriptorAnswers (tail : Oracle) : Oracle:=fun query=>
  if query=0 then .tensorMap2D (alternativeMap 0)
  else if query=1 then .tensorMap2D (alternativeMap 1)
  else tail (query-2)

/-- Ordinary-data choices for a semantic investigation on the UNCHANGED
source. Maps appear at0,561,578,579; the loop suffix starts at580. Entry
ld.param is direct and occupies no slot here. No consistency is asserted. -/
def alternativePrefillOracle (tail : Oracle) : Oracle:=
  Witness.prefixTransferAnswers (alternativeMap 0) (fun _ : Fin (elementCount 0)=>wordZero)
    (Witness.prefixTransferAnswers (alternativeMap 1) (fun _ : Fin (elementCount 1)=>wordZero)
      (lastDescriptorAnswers tail))

def alternativeMapQuery (stage role : Fin 2) : Nat:=
  if stage.val=0 then 561*role.val else 578+role.val

theorem alternative_prefill_map (tail : Oracle) (stage role : Fin 2) :
    alternativePrefillOracle tail (alternativeMapQuery stage role)=.tensorMap2D (alternativeMap role):=by
  fin_cases stage <;> fin_cases role <;>
    norm_num [alternativePrefillOracle,alternativeMapQuery,Witness.prefixTransferAnswers,elementCount,lastDescriptorAnswers]

theorem alternative_prefill_element (tail : Oracle) (role : Fin 2) (element : Fin (elementCount role)) :
    alternativePrefillOracle tail (alternativeMapQuery 0 role+1+element.val)=.bytes wordZero.size wordZero.bytes:=by
  let last:=lastDescriptorAnswers tail
  let bTail:=Witness.prefixTransferAnswers (alternativeMap 1) (fun _ : Fin (elementCount 1)=>wordZero) last
  fin_cases role
  · have actual:=Witness.prefix_transfer_element (alternativeMap 0) (fun _ : Fin (elementCount 0)=>wordZero) bTail element
    simpa [alternativePrefillOracle,alternativeMapQuery,bTail,last] using actual
  · have first:=Witness.prefix_transfer_tail (alternativeMap 0) (fun _ : Fin (elementCount 0)=>wordZero) bTail (1+element.val)
    have actual:=first.trans (Witness.prefix_transfer_element (alternativeMap 1)
      (fun _ : Fin (elementCount 1)=>wordZero) last element)
    simpa [alternativePrefillOracle,alternativeMapQuery,elementCount,bTail,last,←Nat.add_assoc] using actual

theorem last_descriptor_tail (tail : Oracle) (query : Nat) : lastDescriptorAnswers tail (2+query)=tail query:=by
  have nonzero : 2+query≠0:=by omega
  have notOne : 2+query≠1:=by omega
  simp [lastDescriptorAnswers,nonzero,notOne]

theorem alternative_prefill_tail (tail : Oracle) (query : Nat) :
    alternativePrefillOracle tail (580+query)=tail query:=by
  let last:=lastDescriptorAnswers tail
  let bTail:=Witness.prefixTransferAnswers (alternativeMap 1) (fun _ : Fin (elementCount 1)=>wordZero) last
  have first:=Witness.prefix_transfer_tail (alternativeMap 0) (fun _ : Fin (elementCount 0)=>wordZero)
    bTail (elementCount 1+1+(2+query))
  have second:=Witness.prefix_transfer_tail (alternativeMap 1) (fun _ : Fin (elementCount 1)=>wordZero) last (2+query)
  have third:=last_descriptor_tail tail query
  simpa [alternativePrefillOracle,elementCount,bTail,last,←Nat.add_assoc] using first.trans (second.trans third)

#print axioms alternative_prefill_map
#print axioms alternative_prefill_element
#print axioms last_descriptor_tail
#print axioms alternative_prefill_tail
end HopperMatmul.DescriptorBootstrap
