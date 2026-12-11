import Frontend.NativeAllocationFrameRules
import Common.Proof.Execution.Memory.MemoryDataRules

namespace PTX.Model.Source

/-- Additional allocations cannot change a successful checked access's
virtual footprint or payload. The converse is deliberately not claimed:
allocating a former hole can make a formerly failing access succeed. -/
theorem NativeMemoryExtends.memoryAccess {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (success : MachineState.makeMemoryAccess before thread space raw payload alignment = .ok access) :
    MachineState.makeMemoryAccess after thread space raw payload alignment = .ok access := by
  have input := MachineState.makeMemoryAccess_input_span before thread space raw payload alignment access success
  obtain ⟨address, resolved, sameSpace, sameBase, sameSize, samePayload, positive,
      rawAligned, aligned, matched, allocated⟩ :=
    MachineState.makeMemoryAccess_sound before thread space raw payload alignment access success
  cases access with
  | mk footprint bytes =>
      cases footprint with
      | mk actualSpace actualBase actualSize actualPositive noWrap =>
          dsimp only at sameSpace sameBase sameSize samePayload matched allocated ⊢
          subst actualSpace
          subst actualBase
          subst actualSize
          have sameBytes : bytes = payload.bytes := eq_of_heq samePayload
          subst bytes
          refine MachineState.makeMemoryAccess_of_valid after thread space raw payload alignment address
            ?_ positive rawAligned aligned noWrap ?_ ?_ ?_
          · simpa only [extension.addressing] using resolved
          · simpa only [extension.addressing] using matched
          · intro i
            cases found : before.layout
                ((⟨address.space, address.offset, payload.size, payload.positive, noWrap⟩ : Footprint).byteAt i) with
            | none => have invalid := allocated i; simp only [found, Option.isSome_none, Bool.false_eq_true] at invalid
            | some physical => rw [extension.layout _ _ found]; rfl
          · simpa only [extension.addressing] using input

/-- Fixed parameter input and ordinary Oracle queries retain exactly the
same answers, failures and type checks. This equality does not read layout. -/
theorem NativeMemoryExtends.readLoadValue {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64) (type : ScalarType) :
    MachineState.readLoadValue after thread oracle query space raw type =
      MachineState.readLoadValue before thread oracle query space raw type := by
  simp only [MachineState.readLoadValue, extension.addressing, extension.parameters]

theorem NativeMemoryExtends.readMemoryBytes {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0 < size) :
    MachineState.readMemoryBytes after thread oracle query space raw size positive =
      MachineState.readMemoryBytes before thread oracle query space raw size positive := by
  simp only [MachineState.readMemoryBytes, extension.addressing, extension.parameters]

theorem NativeMemoryExtends.inputNextQuery {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (query : Nat) :
    MachineState.inputNextQuery after thread space raw query =
      MachineState.inputNextQuery before thread space raw query := by
  simp only [MachineState.inputNextQuery, extension.addressing]

theorem NativeMemoryExtends.parameterWriteCheck {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId) (footprint : Footprint) :
    MachineState.checkEntryParameterWrite after thread footprint =
      MachineState.checkEntryParameterWrite before thread footprint := by
  simp only [MachineState.checkEntryParameterWrite, extension.addressing]

theorem NativeMemoryExtends.loadNextQuery {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (load : ScalarLoad) :
    MachineState.loadNextQuery s geometry thread after load =
      MachineState.loadNextQuery s geometry thread before load := by
  simp only [MachineState.loadNextQuery, extension.inputNextQuery]

/-- Forward preservation of a real successful scalar load, including event,
register/backing updates and query cursor. Allocation of former holes does
not justify the inverse implication or arbitrary Kernel correctness. -/
theorem NativeMemoryExtends.evalLoad {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (oracle : Oracle) (load : ScalarLoad)
    (success : s.evalLoad geometry thread before oracle load = .ok next) :
    s.evalLoad geometry thread after oracle load = .ok next := by
  obtain ⟨raw, value, encoded, access, pointer, answer, typed, encoding, narrow,
      generic, made, legal, formed, nextState⟩ :=
    MachineState.evalLoad_data_provenance s next geometry thread before oracle load success
  have newMade := extension.memoryAccess (geometry.threadId thread) load.space raw encoded encoded.size access made
  simpa only [MachineState.evalLoad, pointer, extension.readLoadValue, answer,
    encoding, made, newMade, extension.loadNextQuery, bind, Except.bind, pure, Except.pure] using success

theorem NativeMemoryExtends.evalStore {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (s next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (store : ScalarStore)
    (success : s.evalStore geometry thread before store = .ok next) :
    s.evalStore geometry thread after store = .ok next := by
  obtain ⟨raw, value, encoded, access, pointer, operand, typed, encoding, narrow,
      generic, notConstant, notParam, made, writable, legal, formed, nextState⟩ :=
    MachineState.evalStore_data_provenance s next geometry thread before store success
  have newMade := extension.memoryAccess (geometry.threadId thread) store.space raw encoded encoded.size access made
  simpa only [MachineState.evalStore, pointer, operand, MachineState.requireTransferType,
    ite_eq_left typed, encoding, made, newMade, extension.parameterWriteCheck,
    bind, Except.bind, pure, Except.pure] using success

/-- For an actual original checked access, extension preserves its complete
physical-byte/value relation in BOTH directions. Newly allocated holes are
irrelevant because every byte of this footprint was already allocated. -/
theorem NativeMemoryExtends.memoryAccess_physical_iff {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (success : MachineState.makeMemoryAccess before thread space raw payload alignment = .ok access)
    (physical : PhysicalByte) (value : SymbolicByte) :
    access.atPhysical before.layout physical value ↔ access.atPhysical after.layout physical value := by
  obtain ⟨address, resolved, sameSpace, sameBase, sameSize, samePayload, positive,
      rawAligned, aligned, matched, allocated⟩ :=
    MachineState.makeMemoryAccess_sound before thread space raw payload alignment access success
  rw [MemoryAccess.atPhysical_iff_index, MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨index, mapped, bytes⟩
    exact ⟨index, extension.layout _ _ mapped, bytes⟩
  · rintro ⟨index, mapped, bytes⟩
    cases old : before.layout (access.footprint.byteAt index) with
    | none =>
        have invalid := allocated index
        simp only [old, Option.isSome_none, Bool.false_eq_true] at invalid
    | some original =>
        have fixed := extension.layout _ _ old
        have same : original = physical := Option.some.inj (fixed.symm.trans mapped)
        exact ⟨index, by simpa only [same] using old, bytes⟩

/-- Actual native parameter decoding installs the same decoded immutable
image in both environments; the allocation extension remains valid. -/
theorem NativeMemoryExtends.withParameters {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (image : EntryParameterImage) :
    NativeMemoryExtends {before with entryParameters := image} {after with entryParameters := image} :=
  ⟨extension.addressing, rfl, extension.layout⟩

#print axioms NativeMemoryExtends.memoryAccess_physical_iff
#print axioms NativeMemoryExtends.withParameters
#print axioms NativeMemoryExtends.loadNextQuery
#print axioms NativeMemoryExtends.evalLoad
#print axioms NativeMemoryExtends.evalStore
#print axioms NativeMemoryExtends.memoryAccess
#print axioms NativeMemoryExtends.readLoadValue
#print axioms NativeMemoryExtends.readMemoryBytes
#print axioms NativeMemoryExtends.inputNextQuery
#print axioms NativeMemoryExtends.parameterWriteCheck
end PTX.Model.Source
