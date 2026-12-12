import Frontend.NativeExecutionFrameRules

namespace PTX.Model.Source

/-- Reverse a successful enlarged access only after proving that ALL its
actual footprint bytes were already allocated. The premise is discharged
from actual source/layout protocol facts in kernel migration,not added to Pre.
An arbitrary enlarged success cannot in general be reversed. -/
theorem NativeMemoryExtends.memoryAccess_reverse {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (success : MachineState.makeMemoryAccess after thread space raw payload alignment=.ok access)
    (allocated : ∀ i,(before.layout (access.footprint.byteAt i)).isSome=true) :
    MachineState.makeMemoryAccess before thread space raw payload alignment=.ok access := by
  have input := MachineState.makeMemoryAccess_input_span after thread space raw payload alignment access success
  obtain ⟨address,resolved,sameSpace,sameBase,sameSize,samePayload,positive,
    rawAligned,aligned,matched,afterAllocated⟩ :=
    MachineState.makeMemoryAccess_sound after thread space raw payload alignment access success
  cases access with
  | mk footprint bytes =>
    cases footprint with
    | mk actualSpace actualBase actualSize actualPositive noWrap =>
      dsimp only at sameSpace sameBase sameSize samePayload allocated ⊢
      subst actualSpace
      subst actualBase
      subst actualSize
      have sameBytes : bytes=payload.bytes := eq_of_heq samePayload
      subst bytes
      refine MachineState.makeMemoryAccess_of_valid before thread space raw payload alignment address
        ?_ positive rawAligned aligned noWrap ?_ allocated ?_
      · simpa only [extension.addressing] using resolved
      · simpa only [extension.addressing] using matched
      · simpa only [extension.addressing] using input

#print axioms NativeMemoryExtends.memoryAccess_reverse
end PTX.Model.Source
