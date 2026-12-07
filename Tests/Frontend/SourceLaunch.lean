import Frontend.Launch
namespace PTX.Model.Tests.SourceLaunch
open PTX.Model Source

theorem zero_grid_rejected : validateSourceLaunch {}
    ⟨⟨0,0⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩=
      .error "invalid structural launch geometry":=rfl

theorem reqntid_checks_dimensions : validateSourceLaunch ⟨some ⟨2,1,1⟩,none⟩
    ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,2,1⟩,⟨1,1,1⟩⟩=
      .error "launch disagrees with .reqntid":=rfl

theorem maxntid_checks_total : validateSourceLaunch ⟨none,some ⟨32,2,1⟩⟩
    ⟨⟨0,0⟩,⟨1,1,1⟩,⟨65,1,1⟩,⟨1,1,1⟩⟩=
      .error "launch exceeds .maxntid total":=rfl

theorem maxntid_accepts_equal_total_different_axes : validateSourceLaunch ⟨none,some ⟨32,2,1⟩⟩
    ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,64,1⟩,⟨1,1,1⟩⟩=.ok ():=rfl
def header : PTXModuleHeader:=⟨⟨9,4⟩,⟨"sm_90a",90,.architecture,⟨8,0⟩⟩,.b64,none⟩
theorem mismatched_global_width_rejected : validateSourceAddressWidths header
    ⟨.b64,.b32,.b64,.b32,.b32,.b64⟩=
      .error "source address_size disagrees with connected generic/global/parameter widths":=rfl
theorem state_specific_shared_width_retained : validateSourceAddressWidths header
    ⟨.b64,.b64,.b64,.b32,.b32,.b64⟩=.ok ():=rfl

def pointerGeometry : LaunchGeometry :=
  ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def pointerDeclaration : ParameterDecl :=
  ⟨"pointer",".u64",64,1,false,8,some ⟨some .global,16⟩⟩
def pointerSlot : ParameterSlot:=⟨pointerDeclaration,0⟩
def pointerLayout : ParameterLayout:=⟨[pointerSlot],8,8⟩
def pointerMemory (raw : BitVec 64) : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b32,.b64⟩,[]⟩,fun _=>none,
    EntryParameters.imageOfBytes ⟨0,0⟩ 8 (integerBytes 8 raw)⟩

theorem pointer_host_value_read (raw : BitVec 64) :
    EntryParameters.readValue (pointerMemory raw).entryParameters
      (sourceParameterSlotAddress pointerGeometry pointerSlot) (.unsigned .w64)=
      some (.bits 64 raw,encodeInteger .w64 raw) := by
  have bytes : EntryParameters.readBytes (pointerMemory raw).entryParameters
      (sourceParameterSlotAddress pointerGeometry pointerSlot) 8 (by decide)=
      some (encodeInteger .w64 raw) := by
    apply EntryParameters.readBytes_of_image _ _ (encodeInteger .w64 raw)
    · change (0:Nat)+8≤2^64
      decide
    · intro i
      have small : i.val<8:=i.isLt
      have narrow : i.val<2^64:=by omega
      simp only [pointerMemory,EntryParameters.imageOfBytes,sourceParameterSlotAddress,
        pointerGeometry,pointerSlot,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits,BitVec.zero_add,
        ↓reduceIte]
      change (if h : (BitVec.ofNat 64 i.val).toNat<8 then
        some (integerBytes 8 raw ⟨(BitVec.ofNat 64 i.val).toNat,h⟩) else none)=
          some (integerBytes 8 raw i)
      have index : (BitVec.ofNat 64 i.val).toNat=i.val := by
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt narrow]
      have within : (BitVec.ofNat 64 i.val).toNat<8 := by omega
      rw [dif_pos within]
      exact congrArg some (congrArg (integerBytes 8 raw) (Fin.ext index))

  simp only [EntryParameters.readValue,EntryParameters.storageShape,IntegerWidth.bytes,IntegerWidth.bits,bind,Option.bind,pure,bytes]
  rw [EntryParameters.decodePayload_unsigned .w64 raw]
  rfl

theorem pointer_slot_value_from_real_host_image (raw : BitVec 64) :
    readSourcePointerSlot pointerGeometry (pointerMemory raw) pointerSlot=.ok raw := by
  simp only [readSourcePointerSlot,show sourcePointerStorageWidth pointerSlot.declaration=.ok .w64 from rfl,
    bind,Except.bind,pointer_host_value_read,pure,Except.pure]
  rfl

theorem aligned_unused_global_pointer_does_not_require_allocated_pointee :
    validateSourcePointerAttributes pointerLayout pointerGeometry (pointerMemory 16)=.ok () := by
  simp only [validateSourcePointerAttributes,pointerLayout,List.forM_eq_forM,List.forM_cons,List.forM_nil,
    validateSourcePointerSlot,show pointerSlot.declaration.pointer=some ⟨some .global,16⟩ from rfl]
  rw [pointer_slot_value_from_real_host_image]
  rfl

theorem misaligned_host_pointer_is_rejected_at_runtime_abi :
    validateSourcePointerAttributes pointerLayout pointerGeometry (pointerMemory 17)=
      .error "pointer parameter value violates pointee alignment" := by
  simp only [validateSourcePointerAttributes,pointerLayout,List.forM_eq_forM,List.forM_cons,List.forM_nil,
    validateSourcePointerSlot,show pointerSlot.declaration.pointer=some ⟨some .global,16⟩ from rfl]
  rw [pointer_slot_value_from_real_host_image]
  rfl

#print axioms pointer_host_value_read
#print axioms pointer_slot_value_from_real_host_image
#print axioms aligned_unused_global_pointer_does_not_require_allocated_pointee
#print axioms misaligned_host_pointer_is_rejected_at_runtime_abi

end PTX.Model.Tests.SourceLaunch
