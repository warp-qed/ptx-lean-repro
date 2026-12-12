import Tests.Execution.MessagePassing.Kernel
import Common.Proof.Values.IntegerTypedMemorySourceRules
import Common.Proof.Execution.Memory.LoadSourceRules

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def storeInstruction (cell : Fin 2) : ScalarStore :=
  ⟨.unsigned .w32,.global,(if cell.val = 0 then weak else release),.register 1,address cell⟩
def loadInstruction (cell : Fin 2) : ScalarLoad :=
  ⟨.unsigned .w32,.global,(if cell.val = 0 then weak else acquire),
    (if cell.val = 0 then 2 else 1),address cell⟩
def writeNext (state : MachineState) (cell : Fin 2) (word : BitVec 32) : MachineState :=
  (state.emitMemory geometry (coord 0)
    ⟨.gpuThread (thread 0),.store,(storeInstruction cell).attributes,none,some (access cell word)⟩).advance
def readNext (state : MachineState) (cell : Fin 2) (word : BitVec 32) : MachineState :=
  ({(state.emitMemory geometry (coord 1)
    ⟨.gpuThread (thread 1),.load,(loadInstruction cell).attributes,some (access cell word),none⟩).advance
    with query := state.query+1}).write (loadInstruction cell).dst (.bits 32 word)

theorem access_valid (t cell : Fin 2) (value : BitVec 32) :
    MachineState.makeMemoryAccess memory (thread t) .global
      (BitVec.ofNat 64 (4*cell.val)) ⟨4,by decide,integerBytes 4 value⟩ 4 = .ok (access cell value) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory (thread t) .global
    (BitVec.ofNat 64 (4*cell.val)) ⟨4,by decide,integerBytes 4 value⟩ 4
      ⟨.global 0,BitVec.ofNat 64 (4*cell.val)⟩
  all_goals fin_cases t <;> fin_cases cell
  all_goals first | decide | (unfold AddressModel.footprintMatches; intro i; fin_cases i <;> rfl) | (intro i; fin_cases i <;> rfl)

theorem pointer (state : MachineState) (t cell : Fin 2) :
    state.memoryPointer geometry (coord t) (address cell) = .ok (BitVec.ofNat 64 (4*cell.val)) := by
  fin_cases t <;> fin_cases cell <;> rfl

theorem loadValue (oracle : Oracle) (query : Nat) (cell : Fin 2) (word : BitVec 32)
    (answer : oracle query = .scalar (.bits 32 word)) :
    MachineState.readLoadValue memory (thread 1) oracle query .global
      (BitVec.ofNat 64 (4*cell.val)) (.unsigned .w32) = .ok (.bits 32 word) := by
  fin_cases cell <;>
    simp [MachineState.readLoadValue, memory, AddressModel.entryParameterAddress,
      AddressModel.parameterAliasOfGlobal, AddressModel.parameterAliasWindows,
      MachineState.readOracle, answer, MachineState.requireLoadType, MachineState.requireType,
      ScalarType.accepts, IntegerWidth.bits, pure, bind, Except.bind, Except.pure, Except.mapError]

theorem actual_store (state : MachineState) (cell : Fin 2) (word : BitVec 32)
    (value : state.operand geometry (coord 0) (.register 1) = .ok (.bits 32 word)) :
    state.evalStore geometry (coord 0) memory (storeInstruction cell) = .ok (writeNext state cell word) := by
  classical
  have raw := pointer state 0 cell
  have made := access_valid 0 cell word
  have encoded : encodeMemoryValue (.unsigned .w32) (.bits 32 word) =
      some ⟨4,by decide,integerBytes 4 word⟩ := rfl
  have check : MachineState.checkEntryParameterWrite memory (thread 0) (access cell word).footprint = .ok () := by
    fin_cases cell <;> rfl
  unfold MachineState.evalStore
  simp only [storeInstruction, raw, value, bind, Except.bind]
  simp only [MachineState.requireTransferType, ScalarType.acceptsRegister,
    show (ScalarType.unsigned .w32).accepts (.bits 32 word) from rfl,
    ite_true, pure, Except.pure, bind, Except.bind]
  erw [encoded]
  simp only [bind, Except.bind, show ¬8 < 4 from by decide, ite_false]
  fin_cases cell
  all_goals simp only [Fin.val_zero, Fin.val_one, ite_true, ite_false, Nat.one_ne_zero,
    weak, release, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
  all_goals erw [made]
  all_goals
    simp only [bind, Except.bind]
    erw [check]
    simp [writeNext, storeInstruction, access, ordinaryStoreWritable, ordinaryMemorySemanticsIn,
      MemoryOperation.wellFormed, MemoryAttributes.wellFormed, weak, release, thread,
      pure, bind, Except.bind, Except.pure]

theorem actual_load (state : MachineState) (oracle : Oracle) (cell : Fin 2) (word : BitVec 32)
    (answer : oracle state.query = .scalar (.bits 32 word)) :
    state.evalLoad geometry (coord 1) memory oracle (loadInstruction cell) = .ok (readNext state cell word) := by
  classical
  have raw := pointer state 1 cell
  have reading := loadValue oracle state.query cell word answer
  have made := access_valid 1 cell word
  have encoded : encodeMemoryValue (.unsigned .w32) (.bits 32 word) =
      some ⟨4,by decide,integerBytes 4 word⟩ := rfl
  unfold MachineState.evalLoad
  simp only [loadInstruction, raw, bind, Except.bind]
  erw [reading]
  simp only [bind, Except.bind]
  erw [encoded]
  simp only [pure, Except.pure, bind, Except.bind, show ¬8 < 4 from by decide, ite_false]
  fin_cases cell
  all_goals simp only [Fin.val_zero, Fin.val_one, ite_true, ite_false, Nat.one_ne_zero,
    weak, acquire, beq_self_eq_true, Bool.not_true, Bool.false_eq_true]
  all_goals erw [made]
  all_goals simp [readNext, loadInstruction, access, ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed, MemoryAttributes.wellFormed, weak, acquire, thread,
    MachineState.loadNextQuery, MachineState.inputNextQuery, memory,
    AddressModel.entryParameterAddress, AddressModel.parameterAliasOfGlobal,
    AddressModel.parameterAliasWindows, pure, bind, Except.bind, Except.pure]
  all_goals rfl

/-- A successful actual ordinary load supplies its typed answer; no
expected value or consistency premise is used to recover it. -/
theorem load_success_source (state next : MachineState) (oracle : Oracle) (cell : Fin 2)
    (success : state.evalLoad geometry (coord 1) memory oracle (loadInstruction cell) = .ok next) :
    ∃ word : BitVec 32, oracle state.query = .scalar (.bits 32 word) ∧ next = readNext state cell word := by
  obtain ⟨raw, value, payload, reading, found, fetched, typed, _⟩ :=
    MachineState.evalLoad_data_provenance state next geometry (coord 1) memory oracle _ success
  obtain ⟨word, same⟩ := ScalarType.unsigned_memory_word .w32 value typed
  subst value
  have equal := Except.ok.inj ((pointer state 1 cell).symm.trans found)
  subst raw
  have ordinary : memory.addressing.entryParameterAddress (thread 1) .global
      (BitVec.ofNat 64 (4*cell.val)) = .ok none := by fin_cases cell <;> rfl
  have answer := MachineState.readLoadValue_oracle_of_nonparam memory (thread 1) oracle state.query
    .global (BitVec.ofNat 64 (4*cell.val)) (.unsigned .w32) (.bits 32 word)
    (by intro impossible; cases impossible) ordinary fetched
  have forward := actual_load state oracle cell word answer
  exact ⟨word, answer, Except.ok.inj (success.symm.trans forward)⟩

#print axioms access_valid
#print axioms actual_store
#print axioms actual_load
#print axioms load_success_source
end PTX.Model.Tests.MessagePassing
