import Kernels.HopperMatmulParam.WitnessPrefillTransferFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- All four actual source prefill calls carry initial-global payloads.
The Oracle suffix stays arbitrary; only the already-selected prefix is used. -/
theorem entry_prefill_transfer_access_facts
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (snapshot : EntrySnapshot p initial profile thread
      (prefillOracle (initialPrefillPayload p initial) tail))
    (producer : producerFlag p thread=true) :
    let O := prefillOracle (initialPrefillPayload p initial) tail
    let entry := prefillEntry p thread (runState p profile initial thread O 4)
    ∃ a0 b0 a1,
      TmaTransfer p initial thread O (initialTmaSpec 0 0) (expectResult p thread 0 entry) a0 ∧
      TmaTransfer p initial thread O (initialTmaSpec 0 1) a0 b0 ∧
      TmaTransfer p initial thread O (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1 ∧
      TmaTransfer p initial thread O (initialTmaSpec 1 1) a1 snapshot.prefill ∧
      TransferAccessFacts p initial thread (expectResult p thread 0 entry) a0 (initialTmaSpec 0 0)
        ⟨0,by have lower:=pre.atLeastTwoSlices;omega⟩ 0 0
        (fun element=>matrixCopyPayload p initial 0 0 element.val) ∧
      TransferAccessFacts p initial thread a0 b0 (initialTmaSpec 0 1)
        ⟨0,by have lower:=pre.atLeastTwoSlices;omega⟩ 0 1
        (fun element=>matrixCopyPayload p initial 0 1 element.val) ∧
      TransferAccessFacts p initial thread (expectResult p thread 1 b0) a1 (initialTmaSpec 1 0)
        ⟨1,by have lower:=pre.atLeastTwoSlices;omega⟩ 1 0
        (fun element=>matrixCopyPayload p initial 1 0 element.val) ∧
      TransferAccessFacts p initial thread a1 snapshot.prefill (initialTmaSpec 1 1)
        ⟨1,by have lower:=pre.atLeastTwoSlices;omega⟩ 1 1
        (fun element=>matrixCopyPayload p initial 1 1 element.val) ∧
      snapshot.prefill.query=2304 := by
  dsimp only
  let O := prefillOracle (initialPrefillPayload p initial) tail
  let entry := prefillEntry p thread (runState p profile initial thread O 4)
  rcases snapshot.prefillData with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,unchanged⟩
  · have maps := snapshot.prefill_descriptor_pointers p profile initial a b pre
      thread O a0 b0 a1 da0 db0 da1 db1
    have entryEq : entry=prefillStart p thread := by
      dsimp only [entry]
      have fixed := actual_fixed_entry p profile initial a b pre thread O
      change runState p profile initial thread O 4=fixedEntry p thread at fixed
      rw [fixed]
    have qA0 : (expectResult p thread 0 entry).query=prefillDataQuery 0 0 := by
      rw [entryEq]
      exact (prefill_dispatch_frame p thread).2.2.1
    have fa0 := initial_transfer_access_facts_of_prefill_oracle p initial a b pre thread tail
      (expectResult p thread 0 entry) a0 0 0 da0 maps.1 qA0
    have qB0 : a0.query=prefillDataQuery 0 1 := by
      simpa [qA0,prefillDataQuery,roleElementCount] using fa0.1
    have fb0 := initial_transfer_access_facts_of_prefill_oracle p initial a b pre thread tail
      a0 b0 0 1 db0 maps.2.1 qB0
    have qA1 : (expectResult p thread 1 b0).query=prefillDataQuery 1 0 := by
      have actual : b0.query=prefillDataQuery 1 0 := by
        simpa [qB0,prefillDataQuery,roleElementCount] using fb0.1
      simpa only [expectResult,MachineState.advance] using actual
    have fa1 := initial_transfer_access_facts_of_prefill_oracle p initial a b pre thread tail
      (expectResult p thread 1 b0) a1 1 0 da1 maps.2.2.1 qA1
    have qB1 : a1.query=prefillDataQuery 1 1 := by
      simpa [qA1,prefillDataQuery,roleElementCount] using fa1.1
    have fb1 := initial_transfer_access_facts_of_prefill_oracle p initial a b pre thread tail
      a1 snapshot.prefill 1 1 db1 maps.2.2.2 qB1
    refine ⟨a0,b0,a1,da0,db0,da1,db1,fa0.2,fb0.2,fa1.2,fb1.2,?_⟩
    simpa [qB1,prefillDataQuery,roleElementCount] using fb1.1
  · rw [producer] at flag
    cases flag

#print axioms entry_prefill_transfer_access_facts
end HopperMatmulParam.Witness
