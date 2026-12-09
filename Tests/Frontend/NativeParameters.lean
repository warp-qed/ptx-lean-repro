import Frontend.NativeParameters
import Common.PTX.Base.ParameterImageRules

namespace PTX.Model.Tests.NativeParameters
open PTX.Model.Source
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem f32_one_and_half : NativeFloatInput.decodeFinite .f32 0x3fc00000=some (3/2) := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem f32_negative_192 : NativeFloatInput.decodeFinite .f32 0xc3400000=some (-192) := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem f64_negative_192 : NativeFloatInput.decodeFinite .f64 0xc068000000000000=some (-192) := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem f32_smallest_subnormal : NativeFloatInput.decodeFinite .f32 1=some (1/2^149) := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem f64_smallest_subnormal : NativeFloatInput.decodeFinite .f64 1=some (1/2^1074) := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem half_one : NativeFloatInput.decodeFinite .f16 0x3c00=some 1 := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem bfloat_one : NativeFloatInput.decodeFinite .bf16 0x3f80=some 1 := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem negative_zero_is_real_zero : NativeFloatInput.decodeFinite .f32 0x80000000=some 0 := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem f32_infinity_rejected : NativeFloatInput.decodeFinite .f32 0x7f800000=none := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]
theorem f32_nan_rejected : NativeFloatInput.decodeFinite .f32 0x7fc00001=none := by
  norm_num [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,NativeFloatInput.scale,
    FloatFormat.bytes,BitVec.getLsbD]

def u32decl : ParameterDecl:=⟨"value",".u32",32,1,false,4,none⟩
def u32layout : ParameterLayout:=⟨[⟨u32decl,0⟩],4,4⟩
def nativeU32 : List (BitVec 8):=[0x78,0x56,0x34,0x12]

theorem native_integer_bytes_retained :
    nativeParameterBytes .b64 u32layout nativeU32=
      .ok [.bits 0x78,.bits 0x56,.bits 0x34,.bits 0x12] := by
  cbv

theorem truncated_buffer_rejected :
    (nativeParameterBytes .b64 u32layout [0x78,0x56]).isOk=false := by
  cbv

def nativeF32Bytes : Fin 4 → BitVec 8:=bitBytes 4 0x3fc00000

theorem finite_f32_becomes_actual_real_fragments :
    nativeFloatParameterWrites (List.ofFn nativeF32Bytes) .f32 0=
      .ok ((List.finRange 4).map fun i=>
        (i.val,realBytes .f32 ((3/2 : ℚ) : ℝ) i)) := by
  apply nativeFloatParameterWrites_of_slice (buffer:=List.ofFn nativeF32Bytes)
    (format:=.f32) (offset:=0) (bytes:=nativeF32Bytes) (value:=3/2)
  · simp [nativeParameterSlice,nativeF32Bytes,FloatFormat.bytes]
  · rw [show EntryParameters.assembleLittleEndian FloatFormat.f32.bytes nativeF32Bytes=
        (0x3fc00000 : BitVec 32) from EntryParameters.assembleLittleEndian_bitBytes 4 _]
    exact f32_one_and_half

#print axioms finite_f32_becomes_actual_real_fragments
#print axioms f32_smallest_subnormal
#print axioms native_integer_bytes_retained
end PTX.Model.Tests.NativeParameters
