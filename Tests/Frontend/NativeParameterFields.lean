import Tests.Frontend.NativeParameters

namespace PTX.Model.Tests.NativeParameterFields
open PTX.Model.Source
open PTX.Model.Tests.NativeParameters
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def declaration : ParameterDecl:=⟨"args",".b8",8,8,true,4,none⟩
def layout : ParameterLayout:=⟨[⟨declaration,0⟩],8,4⟩
def field : NativeParameterFloatField:=⟨"args",4,.f32,1⟩
def header : List (BitVec 8):=[0x78,0x56,0x34,0x12]
def buffer : List (BitVec 8):=header++List.ofFn nativeF32Bytes
def value : ℝ:=((3/2 : ℚ) : ℝ)
def patches : List (Nat × SymbolicByte):=
  (List.finRange 4).map fun i=>(4+i.val,realBytes .f32 value i)
def output : List SymbolicByte:=header.map SymbolicByte.bits++List.ofFn (realBytes .f32 value)

theorem float_field_actual_bytes :
    nativeFloatParameterWrites buffer .f32 4=.ok patches := by
  apply nativeFloatParameterWrites_of_slice (buffer:=buffer) (format:=.f32)
    (offset:=4) (bytes:=nativeF32Bytes) (value:=3/2)
  · simp [nativeParameterSlice,buffer,header,FloatFormat.bytes]
  · rw [show EntryParameters.assembleLittleEndian FloatFormat.f32.bytes nativeF32Bytes=
        (0x3fc00000 : BitVec 32) from EntryParameters.assembleLittleEndian_bitBytes 4 _]
    exact f32_one_and_half

theorem checked_field_patches :
    nativeParameterFieldWrites buffer layout field=.ok patches := by
  simp [nativeParameterFieldWrites,layout,declaration,field,ParameterDecl.bytes,
    FloatFormat.bytes,float_field_actual_bytes,bind,Except.bind,pure,Except.pure]

theorem declared_raw_bytes_need_no_patches :
    layout.slots.mapM (nativeParameterSlotWrites buffer)=.ok [[]] := by
  have raw:=nativeParameterSlotWrites_integer buffer ⟨declaration,0⟩ (.raw .w8)
    (by cbv) ⟨.w8,Or.inl rfl⟩ (by simp [buffer,header,declaration,ParameterDecl.bytes])
  simp [layout,raw,bind,Except.bind,pure,Except.pure]

/-- A raw ABI structure retains its integer/header bytes while decoding the
finite float member from its actual host bytes. The field carries no value. -/
theorem raw_struct_header_and_float :
    nativeParameterBytes .b64 layout buffer [field]=.ok output := by
  have structured : [field].mapM (nativeParameterFieldWrites buffer layout)=.ok [patches] := by
    simp [checked_field_patches]
  have normalized:=nativeParameterBytes_of_patch_groups .b64 layout buffer [field]
    [[]] [patches] (by decide) (by simp [layout,buffer,header])
      declared_raw_bytes_need_no_patches structured
      (by decide)
  exact normalized.trans (congrArg Except.ok (by rfl))

def image (launch : LaunchId) : EntryParameterImage :=
  EntryParameters.imageOfBytes launch output.length (fun i=>output[i.val])

theorem structured_entry_image (launch : LaunchId) :
    nativeEntryParameterImage launch .b64 layout buffer [field]=.ok (image launch) := by
  exact nativeEntryParameterImage_of_bytes launch .b64 layout buffer output
    (fields:=[field]) raw_struct_header_and_float

/-- The normalized structure reaches the existing immutable parameter reader.
There is no Oracle argument and no separate typed-field load semantics. -/
theorem structured_field_fixed_read (launch : LaunchId) :
    EntryParameters.readValue (image launch)
      ⟨.kernelParam launch.device launch.grid,4⟩ (.float .f32)=
      some (.real .f32 value,⟨FloatFormat.f32.bytes,FloatFormat.f32.bytes_positive,realBytes .f32 value⟩) := by
  have bytes : ∀ i : Fin 4,
      image launch ⟨.kernelParam launch.device launch.grid,
        (4 : BitVec 64)+BitVec.ofNat 64 i.val⟩=some (realBytes .f32 value i) := by
    intro i
    fin_cases i <;> simp [image,output,header,EntryParameters.imageOfBytes,FloatFormat.bytes]
    all_goals exact ⟨by decide,rfl⟩
  have read:=EntryParameters.readBytes_of_image (image launch)
    ⟨.kernelParam launch.device launch.grid,4⟩
    ⟨FloatFormat.f32.bytes,FloatFormat.f32.bytes_positive,realBytes .f32 value⟩ (by change 8≤2^64;decide) bytes
  simp only [EntryParameters.readValue,EntryParameters.storageShape,bind,Option.bind,pure]
  rw [read]
  change (EntryParameters.decodePayload (.float .f32)
    ⟨FloatFormat.f32.bytes,FloatFormat.f32.bytes_positive,realBytes .f32 value⟩ >>= fun decoded=>some (decoded,_))=_
  rw [EntryParameters.decodePayload_float]
  rfl

theorem unknown_field_parameter_rejected :
    (nativeParameterFieldWrites buffer layout {field with parameter:="missing"}).isOk=false := by
  cbv

theorem field_crossing_abi_extent_rejected :
    (nativeParameterFieldWrites buffer layout {field with offset:=6}).isOk=false := by
  cbv

theorem field_cannot_replace_integer_parameter :
    (nativeParameterFieldWrites nativeU32 u32layout ⟨"value",0,.f32,1⟩).isOk=false := by
  cbv

theorem overlapping_float_fields_rejected :
    (nativeParameterBytes .b64 layout buffer [field,field]).isOk=false := by
  have duplicate : ¬ (patches.map Prod.fst++patches.map Prod.fst).Nodup := by decide
  simp [nativeParameterBytes,show layout.validFor (layout.slots.map ParameterSlot.declaration) .b64=true from by decide,
    nativeParameterSlice,show layout.bytes≤buffer.length from by simp [layout,buffer,header],
    declared_raw_bytes_need_no_patches,checked_field_patches,duplicate,
    bind,Except.bind,pure,Except.pure,throw,throwThe]
  rfl

#print axioms float_field_actual_bytes
#print axioms checked_field_patches
#print axioms raw_struct_header_and_float
#print axioms overlapping_float_fields_rejected
#print axioms structured_field_fixed_read
end
end PTX.Model.Tests.NativeParameterFields
