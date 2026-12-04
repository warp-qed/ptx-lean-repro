import Kernels.HopperMatmul.ParameterProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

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

theorem actual_thread_index (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.move (.unsigned .w32) 5 (.special .tidX)))=
      .ok (afterThreadIndex p thread s) := by
  simp [afterThreadIndex,threadWord,MachineState.evalOpcode,MachineState.evalScalar,
    MachineState.readMoveOperand,MachineState.operand,MachineState.requireType,
    ScalarType.accepts,IntegerWidth.bits,specialRegisterValue,
    pure,Except.pure,bind,Except.bind]

theorem actual_producer_compare (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (afterThreadIndex p thread s).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 5)
        (.immediate (.bits 32 0)) none))=
      .ok (afterProducerCompare p thread s) := by
  simp [afterProducerCompare,afterThreadIndex,producerFlag,MachineState.evalOpcode,
    MachineState.evalScalar,MachineState.operand,MachineState.bits,
    MachineState.write,MachineState.advance,PTX.put,IntegerWidth.bits,
    combinePredicates,pure,Except.pure,bind,Except.bind]
  rfl

theorem actual_producer_guard (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (running : s.status=.running) :
    (afterProducerCompare p thread s).step (geometry p) thread profile (memory p) O
      ⟨some ⟨0,true⟩,.scalar (.branch 10)⟩=afterProducerGuard p thread s := by
  cases h : producerFlag p thread <;>
    simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,h,
      MachineState.step,MachineState.predicate,MachineState.evalOpcode,
      MachineState.evalScalar,MachineState.write,MachineState.advance,
      PTX.put,running,pure,Except.pure]

theorem header_of_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=4) (running : s.status=.running)
    (reached : runState p profile thread O 4=s) :
    runState p profile thread O 7=afterProducerGuard p thread s := by
  have h5:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 4
    s (afterThreadIndex p thread s) (.scalar (.move (.unsigned .w32) 5 (.special .tidX)))
    reached running (by rw [pc];exact thread_index_source)
    (actual_thread_index p profile thread O s)
  have h6:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 5
    (afterThreadIndex p thread s) (afterProducerCompare p thread s)
    (.scalar (.compare .eq (.unsigned .w32) 0 none (.register 5)
      (.immediate (.bits 32 0)) none))
    h5 (by simpa only [afterThreadIndex,MachineState.advance,MachineState.write] using running)
    (by change program[s.pc+1]?=_;rw [pc];exact producer_compare_source)
    (actual_producer_compare p profile thread O s)
  change MachineState.tick program (geometry p) thread profile (memory p) O
    (runState p profile thread O 6)=_
  change runState p profile thread O 6=afterProducerCompare p thread s at h6
  rw [h6]
  have hs : (afterProducerCompare p thread s).status=.running := running
  have hp : (afterProducerCompare p thread s).pc=6 := by
    change s.pc+1+1=6
    omega
  simp only [MachineState.tick,hs,hp]
  exact actual_producer_guard p profile thread O s running

theorem complete_header (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    runState p profile thread O 7=
      afterProducerGuard p thread (runState p profile thread O 4) := by
  have params:=complete_parameter_prefix p profile thread O steps complete 4 (by decide)
  exact header_of_parameter_prefix p profile thread O _ params.1 params.2.1 rfl

theorem header_preserves_parameters (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (afterProducerGuard p thread s).registers (slotDst slot)=s.registers (slotDst slot) := by
  have hd0 : slotDst slot≠0 := by fin_cases slot <;> decide
  have hd5 : slotDst slot≠5 := by fin_cases slot <;> decide
  cases h : producerFlag p thread <;>
    simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,h,
      MachineState.advance,MachineState.write,PTX.put,hd0,hd5,Ne.symm hd0,Ne.symm hd5]

#print axioms producer_iff_thread_zero
#print axioms actual_thread_index
#print axioms actual_producer_compare
#print axioms actual_producer_guard
#print axioms header_of_parameter_prefix
#print axioms complete_header
#print axioms header_preserves_parameters
end HopperMatmul
