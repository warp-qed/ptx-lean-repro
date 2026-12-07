import Kernels.HopperMatmulParam.WitnessInitialReadInvariantProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Every prefill read, including all four real copies and their immutable
descriptor reads, agrees with the initial image. The suffix is arbitrary. -/
theorem entry_prefill_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (snapshot : EntrySnapshot p initial profile thread
      (prefillOracle (initialPrefillPayload p initial) tail)) :
    StateInitialReads p initial snapshot.prefill := by
  let O := prefillOracle (initialPrefillPayload p initial) tail
  let entry := prefillEntry p thread (runState p profile initial thread O 4)
  have fixed := actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have entryReads : StateInitialReads p initial entry := by
    apply prefill_entry_initial_reads
    rw [fixed]
    exact fixed_entry_initial_reads p initial a b pre thread
  by_cases producer : producerFlag p thread=true
  · obtain ⟨a0,b0,a1,da0,db0,da1,db1,fa0,fb0,fa1,fb1,query⟩ :=
      entry_prefill_transfer_access_facts p profile initial a b pre thread tail snapshot producer
    have maps := snapshot.prefill_descriptor_pointers p profile initial a b pre
      thread O a0 b0 a1 da0 db0 da1 db1
    have a0Reads := transfer_initial_reads p initial a b pre thread
      (expectResult p thread 0 entry) a0 (initialTmaSpec 0 0) _ 0 0 fa0 maps.1
      (expect_initial_reads p initial thread 0 entry entryReads)
    have b0Reads := transfer_initial_reads p initial a b pre thread
      a0 b0 (initialTmaSpec 0 1) _ 0 1 fb0 maps.2.1 a0Reads
    have a1Reads := transfer_initial_reads p initial a b pre thread
      (expectResult p thread 1 b0) a1 (initialTmaSpec 1 0) _ 1 0 fa1 maps.2.2.1
      (expect_initial_reads p initial thread 1 b0 b0Reads)
    exact transfer_initial_reads p initial a b pre thread
      a1 snapshot.prefill (initialTmaSpec 1 1) _ 1 1 fb1 maps.2.2.2 a1Reads
  · rcases snapshot.prefillData with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,unchanged⟩
    · exact False.elim (producer flag)
    · rw [unchanged]
      exact entryReads

#print axioms entry_prefill_initial_reads
end HopperMatmulParam.Witness
