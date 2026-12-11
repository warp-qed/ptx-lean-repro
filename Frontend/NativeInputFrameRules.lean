import Frontend.NativeAllocationFrameRules
import Frontend.NativeMemoryRules

namespace PTX.Model.Source

private theorem frame_bind_success {α β : Type} (input : Except String α)
    (action : α → Except String β) (value : β) (success : (input >>= action) = .ok value) :
    ∃ actual, input = .ok actual ∧ action actual = .ok value := by
  cases input with
  | error reason => cases success
  | ok actual => exact ⟨actual, rfl, success⟩

private theorem frame_mapM_success {α β : Type} (before after : α → Except String β)
    (objects : List α) (preserves : ∀ object value, before object = .ok value → after object = .ok value)
    (values : List β) (success : objects.mapM before = .ok values) : objects.mapM after = .ok values := by
  induction objects generalizing values with
  | nil => simpa only [List.mapM_nil] using success
  | cons object rest ih =>
      cases head : before object with
      | error reason => simp [List.mapM_cons, head, bind, Except.bind] at success
      | ok value =>
          cases tail : rest.mapM before with
          | error reason => simp [List.mapM_cons, head, tail, bind, Except.bind] at success
          | ok others =>
              have newHead := preserves object value head
              have newTail := ih others tail
              simpa only [List.mapM_cons, newHead, newTail, bind, Except.bind, pure, Except.pure] using
                (by simpa only [List.mapM_cons, head, tail, bind, Except.bind, pure, Except.pure] using success)

theorem NativeMemoryExtends.byteWrite {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (device : Nat) (address : BitVec 64)
    (bytes : List SymbolicByte) (index : Fin bytes.length) (write : PhysicalByte × SymbolicByte)
    (success : nativeGlobalByteWrite before device address bytes index = .ok write) :
    nativeGlobalByteWrite after device address bytes index = .ok write := by
  unfold nativeGlobalByteWrite at success ⊢
  cases found : before.layout ⟨.global device, address + BitVec.ofNat 64 index.val⟩ with
  | none => simp [found] at success
  | some physical =>
      rw [extension.layout _ _ found]
      simpa only [found] using success

/-- Preserve actual normalized input writes, including floating-field checks,
address widths and physical alias identities. No new field is zero-filled. -/
theorem NativeMemoryExtends.bufferWrites {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (device : Nat) (buffer : NativeGlobalBuffer)
    (writes : List (PhysicalByte × SymbolicByte))
    (success : nativeGlobalBufferWrites before device buffer = .ok writes) :
    nativeGlobalBufferWrites after device buffer = .ok writes := by
  unfold nativeGlobalBufferWrites at success
  split at success
  · rename_i bound
    obtain ⟨bytes, normalized, success⟩ := frame_bind_success _ _ _ success
    obtain ⟨entries, checked, success⟩ := frame_bind_success _ _ _ success
    have newEntries := traverseFin_of_success (ε := String) bytes.length
      (nativeGlobalByteWrite after device buffer.address bytes) entries (by
        intro i
        exact extension.byteWrite device buffer.address bytes i (entries i)
          (traverseFin_success bytes.length _ entries checked i))
    simpa only [nativeGlobalBufferWrites, extension.addressing, ite_eq_left bound,
      normalized, newEntries, bind, Except.bind, pure, Except.pure] using success
  · cases success

theorem NativeMemoryExtends.inputWrites {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (device : Nat)
    (buffers : List NativeGlobalBuffer) (writes : List (PhysicalByte × SymbolicByte))
    (success : nativeGlobalInputWrites before device buffers = .ok writes) :
    nativeGlobalInputWrites after device buffers = .ok writes := by
  obtain ⟨groups, checked, distinct, equal⟩ := nativeGlobalInputWrites_sound before device buffers writes success
  have newGroups := frame_mapM_success (nativeGlobalBufferWrites before device)
    (nativeGlobalBufferWrites after device) buffers
    (fun buffer writes checked => extension.bufferWrites device buffer writes checked) groups checked
  rw [equal]
  exact nativeGlobalInputWrites_of_groups after device buffers groups newGroups distinct

/-- The ENTIRE total initial map is unchanged after checked input conversion,
not merely values of selected input elements. Unprovided bytes remain the
same arbitrary base image. Kernel execution still needs its own frame proof. -/
theorem NativeMemoryExtends.initialize {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (device : Nat) (base initial : InitialMemory)
    (buffers : List NativeGlobalBuffer)
    (success : initializeNativeGlobalInputs before device base buffers = .ok initial) :
    initializeNativeGlobalInputs after device base buffers = .ok initial := by
  obtain ⟨writes, checked, equal⟩ := initializeNativeGlobalInputs_sound before device base initial buffers success
  rw [equal]
  exact initializeNativeGlobalInputs_of_writes after device base buffers writes
    (extension.inputWrites device buffers writes checked)

/-- Concrete checked table extension reaches the same real input initializer.
This theorem does not silently identify the two different layout functions
or transfer an arbitrary Kernel execution/correctness certificate. -/
theorem checkedNativeAllocationMemory_append_initialized
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (before extra : List NativeAllocation) (oldMemory : MemoryEnvironment)
    (oldChecked : checkedNativeAllocationMemory addressing parameters before = .ok oldMemory)
    (extraValid : nativeAllocationsValid extra)
    (extraFits : ∀ region ∈ extra, region.fitsWidths addressing.widths)
    (cross : ∀ left ∈ before, ∀ right ∈ extra, left.compatible right)
    (device : Nat) (base initial : InitialMemory) (buffers : List NativeGlobalBuffer)
    (initialized : initializeNativeGlobalInputs oldMemory device base buffers = .ok initial) :
    ∃ newMemory, checkedNativeAllocationMemory addressing parameters (before ++ extra) = .ok newMemory ∧
      NativeMemoryExtends oldMemory newMemory ∧
      initializeNativeGlobalInputs newMemory device base buffers = .ok initial := by
  obtain ⟨newMemory, checked, extension⟩ := checkedNativeAllocationMemory_append
    addressing parameters before extra oldMemory oldChecked extraValid extraFits cross
  exact ⟨newMemory, checked, extension, extension.initialize device base initial buffers initialized⟩

#print axioms NativeMemoryExtends.byteWrite
#print axioms NativeMemoryExtends.bufferWrites
#print axioms NativeMemoryExtends.inputWrites
#print axioms NativeMemoryExtends.initialize
#print axioms checkedNativeAllocationMemory_append_initialized
end PTX.Model.Source
