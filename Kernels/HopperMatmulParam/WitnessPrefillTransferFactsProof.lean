import Kernels.HopperMatmulParam.WitnessTmaElementWriteValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Connect one ACTUAL prefill call to the already-selected prefix Oracle.
The source query and immutable map register are supplied by the source
execution, not added to its kernel Pre. -/
theorem initial_transfer_access_facts_of_prefill_oracle
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (state next : MachineState) (stage role : Fin 2)
    (transfer : TmaTransfer p initial thread (prefillOracle (initialPrefillPayload p initial) tail)
      (initialTmaSpec stage role) state next)
    (knownMap : state.memoryPointer (geometry p) thread (initialTmaSpec stage role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (query : state.query=prefillDataQuery stage role) :
    next.query=state.query+roleElementCount role ∧
      TransferAccessFacts p initial thread state next (initialTmaSpec stage role)
        ⟨stage.val,pre_initial_stage_bound p initial a b pre stage⟩ stage role
        (fun element=>matrixCopyPayload p initial stage.val role element.val) := by
  have coordinates := initial_tma_coordinates p thread state stage role
  apply transfer_element_access_facts_of_answers p initial a b pre thread
    (prefillOracle (initialPrefillPayload p initial) tail) state next (initialTmaSpec stage role)
    transfer ⟨stage.val,pre_initial_stage_bound p initial a b pre stage⟩ stage role knownMap
    coordinates.1 coordinates.2.1 coordinates.2.2 rfl _ (by intro element;rfl)
  intro element
  simpa only [query,matrix_prefill_payload_eq] using
    prefill_oracle_element (initialPrefillPayload p initial) tail stage role element

#print axioms initial_transfer_access_facts_of_prefill_oracle
end HopperMatmulParam.Witness
