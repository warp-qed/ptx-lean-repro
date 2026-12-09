import Common.Proof.Execution.Memory.LoadSourceRules
import Common.Proof
namespace PTX.Model.RealMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def load (dst : Register) (address : MemoryOperand) : ScalarLoad :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,dst,address⟩
def store (value : Operand) (address : MemoryOperand) : ScalarStore :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,value,address⟩
def readResult (G : LaunchGeometry) (t : ThreadCoord G) (s : MachineState)
    (dst : Register) (value : ℝ) (access : MemoryAccess SymbolicByte) : MachineState :=
  ({(s.emitMemory G t ⟨.gpuThread (G.threadId t),.load,⟨.weak,none,.generic⟩,some access,none⟩).advance
    with query:=s.query+1}).write dst (.real .f32 value)
def writeResult (G : LaunchGeometry) (t : ThreadCoord G) (s : MachineState)
    (access : MemoryAccess SymbolicByte) : MachineState :=
  (s.emitMemory G t ⟨.gpuThread (G.threadId t),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance

theorem real32_shape (value : Scalar) (typed : (ScalarType.float .f32).accepts value) :
    ∃ x : ℝ,value=.real .f32 x := by
  cases value with
  | predicate _=>cases typed
  | bits _ _=>cases typed
  | packedReal _ _ _=>cases typed
  | real format x=>
    change FloatFormat.f32=format at typed
    cases typed
    exact ⟨x,rfl⟩

theorem successful_load (G : LaunchGeometry) (t : ThreadCoord G)
    (memory : MemoryEnvironment) (O : Oracle) (s next : MachineState)
    (dst : Register) (address : MemoryOperand)
    (ordinary : ∀ raw,memory.addressing.entryParameterAddress (G.threadId t) .global raw=.ok none)
    (success : s.evalLoad G t memory O (load dst address)=.ok next) :
    ∃ (raw : BitVec 64) (value : ℝ) (access : MemoryAccess SymbolicByte),
      s.memoryPointer G t address=.ok raw ∧ O s.query=.scalar (.real .f32 value) ∧
      MachineState.makeMemoryAccess memory (G.threadId t) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      next=readResult G t s dst value access := by
  obtain ⟨raw,value,encoded,access,hr,ho,ht,he,hwide,hproxy,haccess,hsem,hwf,hn⟩:=
    MachineState.evalLoad_data_provenance s next G t memory O (load dst address) success
  have oracleRead:=MachineState.readLoadValue_oracle_of_nonparam
    memory (G.threadId t) O s.query (load dst address).space raw
    (load dst address).type value (by simp [load]) (ordinary raw) ho
  obtain ⟨value,rfl⟩:=real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 value⟩ : EncodedScalar)=some encoded at he
  cases he
  change s.memoryPointer G t address=.ok raw at hr
  refine ⟨raw,value,access,hr,oracleRead,haccess,?_⟩
  have cursor : s.loadNextQuery G t memory (load dst address)=s.query+1:=by
    unfold MachineState.loadNextQuery
    simp only [load,show AddressSpace.global≠.param by decide,ite_eq_right]
    rw [hr]
    simp [MachineState.inputNextQuery,ordinary]
  rw [cursor] at hn
  exact hn

theorem complete_load (P : List Instruction) (G : LaunchGeometry) (t : ThreadCoord G)
    (profile : MachineProfile) (memory : MemoryEnvironment) (O : Oracle)
    (steps index : Nat) (s : MachineState) (dst : Register) (address : MemoryOperand)
    (raw : BitVec 64)
    (complete : (MachineState.run P G t profile memory O steps).status=.exited)
    (reached : MachineState.run P G t profile memory O index=s)
    (running : s.status=.running)
    (fetch : P[s.pc]?=some ⟨none,.load (load dst address)⟩)
    (pointer : s.memoryPointer G t address=.ok raw)
    (ordinary : ∀ raw,memory.addressing.entryParameterAddress (G.threadId t) .global raw=.ok none) :
    ∃ (value : ℝ) (access : MemoryAccess SymbolicByte),
      O s.query=.scalar (.real .f32 value) ∧
      MachineState.makeMemoryAccess memory (G.threadId t) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      MachineState.run P G t profile memory O (index+1)=readResult G t s dst value access := by
  have active : (MachineState.run P G t profile memory O index).status=.running := by
    rw [reached];exact running
  have before:=MachineState.running_index_before_exit P G t profile memory O steps index complete active
  obtain ⟨next,success,runNext⟩:=MachineState.run_unconditional_load_success_of_exit
    P G t profile memory O steps index (load dst address) complete before active (by rw [reached];exact fetch)
  rw [reached] at success
  obtain ⟨actual,value,access,hr,ho,ha,hn⟩:=successful_load G t memory O s next dst address ordinary success
  have equal : actual=raw:=Except.ok.inj (hr.symm.trans pointer)
  subst actual
  exact ⟨value,access,ho,ha,runNext.trans hn⟩

theorem successful_store (G : LaunchGeometry) (t : ThreadCoord G)
    (memory : MemoryEnvironment) (s next : MachineState) (operand : Operand)
    (address : MemoryOperand) (value : ℝ)
    (valueHere : s.operand G t operand=.ok (.real .f32 value))
    (success : s.evalStore G t memory (store operand address)=.ok next) :
    ∃ (raw : BitVec 64) (access : MemoryAccess SymbolicByte),
      s.memoryPointer G t address=.ok raw ∧
      MachineState.makeMemoryAccess memory (G.threadId t) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      next=writeResult G t s access := by
  obtain ⟨raw,actual,encoded,access,hr,hactual,ht,he,hwide,hproxy,hglobal,hparam,haccess,
    hwritable,hsem,hwf,hn⟩:=
    MachineState.evalStore_data_provenance s next G t memory (store operand address) success
  have equal : actual=.real .f32 value:=Except.ok.inj (hactual.symm.trans valueHere)
  subst actual
  change some (⟨4,by decide,realBytes .f32 value⟩ : EncodedScalar)=some encoded at he
  cases he
  exact ⟨raw,access,hr,haccess,hn⟩

theorem complete_store (P : List Instruction) (G : LaunchGeometry) (t : ThreadCoord G)
    (profile : MachineProfile) (memory : MemoryEnvironment) (O : Oracle)
    (steps index : Nat) (s : MachineState) (operand : Operand) (address : MemoryOperand)
    (raw : BitVec 64) (value : ℝ)
    (complete : (MachineState.run P G t profile memory O steps).status=.exited)
    (reached : MachineState.run P G t profile memory O index=s)
    (running : s.status=.running)
    (fetch : P[s.pc]?=some ⟨none,.store (store operand address)⟩)
    (pointer : s.memoryPointer G t address=.ok raw)
    (valueHere : s.operand G t operand=.ok (.real .f32 value)) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess memory (G.threadId t) .global raw
        ⟨4,by decide,realBytes .f32 value⟩ 4=.ok access ∧
      MachineState.run P G t profile memory O (index+1)=writeResult G t s access := by
  have active : (MachineState.run P G t profile memory O index).status=.running := by
    rw [reached];exact running
  have before:=MachineState.running_index_before_exit P G t profile memory O steps index complete active
  obtain ⟨next,success,runNext⟩:=MachineState.run_unconditional_opcode_success_of_exit
    P G t profile memory O steps index (.store (store operand address)) complete before active
    (by rw [reached];exact fetch)
  change (MachineState.run P G t profile memory O index).evalStore G t memory (store operand address)=.ok next at success
  rw [reached] at success
  obtain ⟨actual,access,hr,ha,hn⟩:=successful_store G t memory s next operand address value valueHere success
  have equal : actual=raw:=Except.ok.inj (hr.symm.trans pointer)
  subst actual
  exact ⟨access,ha,runNext.trans hn⟩

#print axioms real32_shape
#print axioms successful_load
#print axioms complete_load
#print axioms successful_store
#print axioms complete_store
end PTX.Model.RealMemory
