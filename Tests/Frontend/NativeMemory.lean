import Tests.Frontend.NativeParameterFields
import Frontend.NativeMemoryRules
import Frontend.NativeLaunch

namespace PTX.Model.Tests.NativeMemory
open PTX.Model.Source
open PTX.Model.Tests.NativeParameterFields
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def floatField : NativeGlobalFloatField:=⟨4,.f32,1⟩
def globalBuffer : NativeGlobalBuffer:=⟨4096,buffer,[floatField]⟩

def memoryLayout : Layout:=fun address=>
  if address.space=.global 0 ∧ 4096≤address.offset.toNat ∧ address.offset.toNat<4104 then
    some ⟨10,address.offset.toNat-4096⟩ else none

def environment : MemoryEnvironment:=
  {addressing:=⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,layout:=memoryLayout}

def writes : List (PhysicalByte × SymbolicByte):=
  List.ofFn fun i : Fin output.length=>(⟨10,i.val⟩,output[i.val])

def initialized (base : InitialMemory) : InitialMemory:=fun byte=>
  ((writes.find? (fun item=>item.1==byte)).map Prod.snd).getD (base byte)

theorem buffer_length : buffer.length=8 := by
  change (header++List.ofFn PTX.Model.Tests.NativeParameters.nativeF32Bytes).length=8
  rw [List.length_append,List.length_ofFn]
  rfl

theorem output_length : output.length=8 := by
  change (header.map SymbolicByte.bits++List.ofFn (realBytes .f32 value)).length=8
  rw [List.length_append,List.length_map,List.length_ofFn]
  rfl

theorem field_actual_bytes :
    nativeGlobalFieldWrites buffer floatField=.ok patches := by
  have extent : 0<1 ∧ 4+1*FloatFormat.f32.bytes≤buffer.length := by
    rw [buffer_length]
    decide
  simp [nativeGlobalFieldWrites,floatField,extent,buffer_length,FloatFormat.bytes,
    float_field_actual_bytes,bind,Except.bind,pure,Except.pure]

theorem native_global_structure_normalized :
    nativeGlobalBufferBytes globalBuffer=.ok output := by
  have groups : [floatField].mapM (nativeGlobalFieldWrites buffer)=.ok [patches] := by
    simp [field_actual_bytes]
  have normalized:=nativeGlobalBufferBytes_of_groups globalBuffer [patches] groups (by decide)
  exact normalized.trans (congrArg Except.ok (by rfl))

theorem global_bytes_mapped_to_actual_allocation :
    nativeGlobalBufferWrites environment 0 globalBuffer=.ok writes := by
  apply nativeGlobalBufferWrites_of_normalized environment 0 globalBuffer output
    (fun i=>⟨10,i.val⟩) native_global_structure_normalized
    (by simp [environment,globalBuffer,buffer,header,AddressWidths.forSpace,AddressWidth.bits])
  intro i
  have inside : i.val<8 := by simpa only [output_length] using i.isLt
  have small : i.val<2^64 := by omega
  have sumSmall : 4096+i.val<2^64 := by omega
  have offset : ((4096 : BitVec 64)+BitVec.ofNat 64 i.val).toNat=4096+i.val := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    norm_num
    omega
  change (if (MemorySpace.global 0=MemorySpace.global 0 ∧
      4096≤((4096 : BitVec 64)+BitVec.ofNat 64 i.val).toNat ∧
      ((4096 : BitVec 64)+BitVec.ofNat 64 i.val).toNat<4104) then
    some (⟨10,((4096 : BitVec 64)+BitVec.ofNat 64 i.val).toNat-4096⟩ : PhysicalByte)
    else none)=some ⟨10,i.val⟩
  rw [offset]
  simp [show 4096≤4096+i.val from by omega,show 4096+i.val<4104 from by omega]

theorem physical_input_writes_checked :
    nativeGlobalInputWrites environment 0 [globalBuffer]=.ok writes := by
  have groups : [globalBuffer].mapM (nativeGlobalBufferWrites environment 0)=.ok [writes] := by
    simp [global_bytes_mapped_to_actual_allocation]
  exact nativeGlobalInputWrites_of_groups environment 0 [globalBuffer] [writes] groups (by decide)

theorem actual_initial_memory_constructed (base : InitialMemory) :
    initializeNativeGlobalInputs environment 0 base [globalBuffer]=.ok (initialized base) :=
  initializeNativeGlobalInputs_of_writes environment 0 base [globalBuffer] writes
    physical_input_writes_checked

/-- The same actual input word is now in I at its original physical allocation,
ready for existing rf(initial)/ValueAgreement. No ordinary load is made direct. -/
theorem native_global_float_initial_bytes (base : InitialMemory) (i : Fin 4) :
    initialized base ⟨10,4+i.val⟩=realBytes .f32 value i := by
  apply initializeNativeGlobalInputs_at_written environment 0 base (initialized base)
    [globalBuffer] writes ⟨10,4+i.val⟩ (realBytes .f32 value i)
      physical_input_writes_checked (actual_initial_memory_constructed base)
  apply List.mem_ofFn.mpr
  refine ⟨⟨4+i.val,by rw [output_length];omega⟩,?_⟩
  fin_cases i <;> rfl

theorem unrelated_initial_byte_preserved (base : InitialMemory) :
    initialized base ⟨11,0⟩=base ⟨11,0⟩ := by
  apply initializeNativeGlobalInputs_frame environment 0 base (initialized base)
    [globalBuffer] writes ⟨11,0⟩ physical_input_writes_checked
      (actual_initial_memory_constructed base)
  decide

theorem unallocated_native_byte_rejected :
    (nativeGlobalBufferWrites {environment with layout:=fun _=>none} 0
      ⟨4096,[1],[]⟩).isOk=false := by
  cbv

theorem aliased_native_buffers_rejected :
    (nativeGlobalInputWrites environment 0 [⟨4096,[1],[]⟩,⟨4096,[2],[]⟩]).isOk=false := by
  cbv

theorem native_address_width_checked :
    (nativeGlobalBufferWrites
      {environment with addressing:={environment.addressing with
        widths:={environment.addressing.widths with globalWidth:=.b32}}}
      0 ⟨0xffffffff,[1,2],[]⟩).isOk=false := by
  cbv

#print axioms native_global_structure_normalized
#print axioms global_bytes_mapped_to_actual_allocation
#print axioms native_global_float_initial_bytes
#print axioms unrelated_initial_byte_preserved
#print axioms aliased_native_buffers_rejected
end
end PTX.Model.Tests.NativeMemory
