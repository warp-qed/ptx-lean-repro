import Common.Proof.Values.Integer16FrameRules
import Kernels.HopperMatmulParam.EntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

noncomputable def runState (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (steps : Nat) : MachineState:=
  MachineState.run program (geometry p) thread profile (memory p initial) oracle steps

def threadWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.localThread.x.val

def afterThreadIndex (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  s.advance.write 5 (.bits 32 (threadWord p thread))

def producerFlag (p : Params) (thread : ThreadCoord (geometry p)) : Bool :=
  integerCompare .eq false (threadWord p thread) 0

def afterProducerCompare (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  (afterThreadIndex p thread s).advance.write 0 (.predicate (producerFlag p thread))

def afterProducerGuard (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  if producerFlag p thread then (afterProducerCompare p thread s).advance
  else {(afterProducerCompare p thread s).advance with pc:=10}

theorem thread_word_nat (p : Params) (thread : ThreadCoord (geometry p)) :
    (threadWord p thread).toNat=thread.localThread.x.val := by
  have h : thread.localThread.x.val<128 := thread.localThread.x.isLt
  change thread.localThread.x.val%4294967296=thread.localThread.x.val
  exact Nat.mod_eq_of_lt (by omega)

theorem producer_iff_thread_zero (p : Params) (thread : ThreadCoord (geometry p)) :
    producerFlag p thread=true ↔ thread.localThread.x.val=0 := by
  simp only [producerFlag,integerCompare,beq_iff_eq]
  constructor
  · intro h
    have hn:=congrArg BitVec.toNat h
    change (threadWord p thread).toNat=0 at hn
    rw [thread_word_nat] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    change (threadWord p thread).toNat=0
    rw [thread_word_nat]
    exact h

theorem thread_index_source : program[4]?=some
    ⟨none,.scalar (.move (.unsigned .w32) 5 (.special .tidX))⟩ := rfl
theorem producer_compare_source : program[5]?=some
    ⟨none,.scalar (.compare .eq (.unsigned .w32) 0 none (.register 5)
      (.immediate (.bits 32 0)) none)⟩ := rfl
theorem producer_guard_source : program[6]?=some
    ⟨some ⟨0,true⟩,.scalar (.branch 10)⟩ := rfl

theorem actual_thread_index (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (.move (.unsigned .w32) 5 (.special .tidX)))=
      .ok (afterThreadIndex p thread s) := by
  simp [afterThreadIndex,threadWord,MachineState.evalOpcode,MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,
    MachineState.readMoveOperand,MachineState.operand,MachineState.requireType,
    ScalarType.accepts,IntegerWidth.bits,specialRegisterValue,
    pure,Except.pure,bind,Except.bind]
  all_goals exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

theorem actual_producer_compare (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (afterThreadIndex p thread s).evalOpcode (geometry p) thread profile (memory p initial) O
      (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 5)
        (.immediate (.bits 32 0)) none))=
      .ok (afterProducerCompare p thread s) := by
  simp [afterProducerCompare,afterThreadIndex,producerFlag,MachineState.evalOpcode,
    MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_producer_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (running : s.status=.running) :
    (afterProducerCompare p thread s).step (geometry p) thread profile (memory p initial) O
      ⟨some ⟨0,true⟩,.scalar (.branch 10)⟩=afterProducerGuard p thread s := by
  cases h : producerFlag p thread <;>
    simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,h,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,
      MachineState.evalScalar,MachineState.writeIntegerResult,
      MachineState.writeInputValue_of_noninteger16,MachineState.writeMemoryValue_of_noninteger16,MachineState.integer16Type,MachineState.write,MachineState.advance,
      PTX.put,running,pure,Except.pure]

theorem header_of_parameter_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=4) (running : s.status=.running)
    (reached : runState p profile initial thread O 4=s) :
    runState p profile initial thread O 7=afterProducerGuard p thread s := by
  have h5:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O 4
    s (afterThreadIndex p thread s) (.scalar (.move (.unsigned .w32) 5 (.special .tidX)))
    reached running (by rw [pc];exact thread_index_source)
    (actual_thread_index p profile initial thread O s)
  have h6:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O 5
    (afterThreadIndex p thread s) (afterProducerCompare p thread s)
    (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 5)
      (.immediate (.bits 32 0)) none))
    h5 (by simpa only [afterThreadIndex,MachineState.advance,MachineState.write] using running)
    (by change program[s.pc+1]?=_;rw [pc];exact producer_compare_source)
    (actual_producer_compare p profile initial thread O s)
  change MachineState.tick program (geometry p) thread profile (memory p initial) O
    (runState p profile initial thread O 6)=_
  change runState p profile initial thread O 6=afterProducerCompare p thread s at h6
  rw [h6]
  have hs : (afterProducerCompare p thread s).status=.running := running
  have hp : (afterProducerCompare p thread s).pc=6 := by
    change s.pc+1+1=6
    omega
  simp only [MachineState.tick,hs,hp]
  exact actual_producer_guard p profile initial thread O s running

/-- Reuse the actual four-instruction input bridge, then execute the real
thread index/producer compare/guard. No completion assumption supplies values. -/
theorem actual_fixed_header (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) :
    runState p profile initial thread oracle 7=afterProducerGuard p thread (fixedEntry p thread):=by
  apply header_of_parameter_prefix p profile initial thread oracle
  · exact (fixed_entry_inputs p thread).2.2.2.2.1
  · rfl
  · exact actual_fixed_entry p profile initial a b pre thread oracle

/-- Exactly the descriptor pointers,C and T survive the header. -/
theorem header_preserves_input (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (register : Register)
    (input : register=4 ∨ register=20 ∨ register=21 ∨ register=22) :
    (afterProducerGuard p thread state).registers register=state.registers register:=by
  have notPredicate : register≠0:=by rcases input with rfl|rfl|rfl|rfl <;> decide
  have notThreadIndex : register≠5:=by rcases input with rfl|rfl|rfl|rfl <;> decide
  cases flag : producerFlag p thread <;>
    simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.advance,MachineState.write,PTX.put,notPredicate,notThreadIndex,
      Ne.symm notPredicate,Ne.symm notThreadIndex]

#print axioms actual_fixed_header
#print axioms header_preserves_input
end HopperMatmulParam
