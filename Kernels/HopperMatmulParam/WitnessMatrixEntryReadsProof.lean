import Kernels.HopperMatmulParam.WitnessEntryInitialReadsProof
import Kernels.HopperMatmulParam.WitnessLoopInitialOrSharedProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem entry_prefill_initial_reads_of_prefix
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O tail : Oracle)
    (snapshot : EntrySnapshot p initial profile thread O)
    (equal : O=prefillOracle (initialPrefillPayload p initial) tail) :
    StateInitialReads p initial snapshot.prefill := by
  subst O
  exact entry_prefill_initial_reads p profile initial a b pre thread tail snapshot

theorem matrix_entry_prefill_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (matrixOracle p initial a b thread)) :
    StateInitialReads p initial snapshot.prefill := by
  by_cases producer : producerFlag p thread=true
  · let tail := loopOracle p (producerFlag p thread) (matrixAnswers p initial a b thread)
      (fun _=>.scalar (.bits 32 0)) p.slices.toNat 0
    have equal : matrixOracle p initial a b thread=prefillOracle (initialPrefillPayload p initial) tail := by
      simp only [matrixOracle,sourceOracle,prefillThreadOracle,tail,producer,↓reduceIte]
    exact entry_prefill_initial_reads_of_prefix p profile initial a b pre thread _ tail snapshot equal
  · have fixed := actual_fixed_entry p profile initial a b pre thread (matrixOracle p initial a b thread)
    change runState p profile initial thread (matrixOracle p initial a b thread) 4=fixedEntry p thread at fixed
    have before : StateInitialReads p initial
        (prefillEntry p thread (runState p profile initial thread (matrixOracle p initial a b thread) 4)) := by
      apply prefill_entry_initial_reads
      rw [fixed]
      exact fixed_entry_initial_reads p initial a b pre thread
    rcases snapshot.prefillData with ⟨enabled,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨disabled,unchanged⟩
    · exact False.elim (producer enabled)
    · rw [unchanged]
      exact before

theorem loop_ready_initial_reads
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateInitialReads p initial state) :
    StateInitialReads p initial (loopReady p thread state) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈(loopInitPrefix state 5).events++[_] at member
  rw [(loop_init_frame state 5 (by decide)).2.2.2.2] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem matrix_entry_ready_initial_reads
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p))
    (snapshot : EntrySnapshot p initial profile thread (matrixOracle p initial a b thread)) :
    StateInitialReads p initial snapshot.ready :=
  loop_ready_initial_reads p initial thread snapshot.prefill
    (matrix_entry_prefill_initial_reads p profile initial a b pre thread snapshot)

#print axioms matrix_entry_ready_initial_reads
end HopperMatmulParam.Witness
