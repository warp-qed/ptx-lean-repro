import Frontend.NativeParameters
import Kernels.MoERouting.SourceLaunchProof
namespace MoERouting.NativeInput
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual host bytes for three pointers and N, at the checked source ABI
slots. No score value or output/Oracle assumption is present. -/
def hostByte (p : Params) (i : Fin 28) : BitVec 8 :=
  if h : i.val<8 then bitBytes 8 p.score0 ⟨i.val,h⟩
  else if h : i.val<16 then bitBytes 8 p.score1 ⟨i.val-8,by omega⟩
  else if h : i.val<24 then bitBytes 8 p.route ⟨i.val-16,by omega⟩
  else bitBytes 4 p.n ⟨i.val-24,by omega⟩
def hostBytes (p : Params) : List (BitVec 8) := List.ofFn (hostByte p)
def layout : Source.ParameterLayout :=
  ⟨[⟨⟨"Score0",".u64",64,1,false,8,none⟩,0⟩,
    ⟨⟨"Score1",".u64",64,1,false,8,none⟩,8⟩,
    ⟨⟨"Route",".u64",64,1,false,8,none⟩,16⟩,
    ⟨⟨"N",".u32",32,1,false,4,none⟩,24⟩],28,8⟩
theorem source_layout : ModuleAdmission.checked.abi.layout=layout := rfl
theorem source_width : ModuleAdmission.checked.header.addressWidth=.b64 := rfl

theorem native_bytes_match_existing_input (p : Params) :
    Source.nativeParameterBytes .b64 layout (hostBytes p)=
      .ok (List.ofFn (parameterByte p)) := by
  have pointerSlot (name : String) (offset : Nat) (bound : offset+8≤28) :
      Source.nativeParameterSlotWrites (hostBytes p)
        ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩=.ok [] := by
    exact Source.nativeParameterSlotWrites_integer (hostBytes p)
      ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩ (.unsigned .w64) (by cbv)
      ⟨.w64,Or.inr (Or.inl rfl)⟩
      (by simpa [hostBytes,Source.ParameterDecl.bytes] using bound)
  have a:=pointerSlot "Score0" 0 (by decide)
  have b:=pointerSlot "Score1" 8 (by decide)
  have c:=pointerSlot "Route" 16 (by decide)
  have n : Source.nativeParameterSlotWrites (hostBytes p)
      ⟨⟨"N",".u32",32,1,false,4,none⟩,24⟩=.ok [] := by
    exact Source.nativeParameterSlotWrites_integer (hostBytes p)
      ⟨⟨"N",".u32",32,1,false,4,none⟩,24⟩ (.unsigned .w32) (by cbv)
      ⟨.w32,Or.inr (Or.inl rfl)⟩ (by simp [hostBytes,Source.ParameterDecl.bytes])
  have groups : layout.slots.mapM (Source.nativeParameterSlotWrites (hostBytes p))=
      .ok [[],[],[],[]] := by
    simp only [layout,List.mapM_cons,List.mapM_nil,a,b,c,n,bind,Except.bind,pure,Except.pure]
  have converted:=Source.nativeParameterBytes_of_empty_writes .b64 layout (hostBytes p)
    [[],[],[],[]] (by decide) (by simp [hostBytes,layout]) groups rfl
  have sameBytes : ((hostBytes p).take 28).mapIdx (fun _ byte=>SymbolicByte.bits byte)=
      List.ofFn (parameterByte p) := by
    have length : (hostBytes p).length=28 := by simp [hostBytes]
    have retained : (hostBytes p).take 28=hostBytes p := by
      simpa only [length] using (List.take_length : (hostBytes p).take (hostBytes p).length=hostBytes p)
    rw [retained]
    apply List.ext_getElem
    · simp only [List.length_mapIdx,hostBytes,List.length_ofFn]
    · intro index first last
      have bound : index<28 := by simpa [hostBytes] using last
      simp only [List.getElem_mapIdx,hostBytes,List.getElem_ofFn]
      by_cases a : index<8
      · simp [hostByte,parameterByte,integerBytes,a]
      · by_cases b : index<16
        · simp [hostByte,parameterByte,integerBytes,a,b]
        · by_cases c : index<24
          · simp [hostByte,parameterByte,integerBytes,a,b,c]
          · simp [hostByte,parameterByte,integerBytes,a,b,c]
  exact converted.trans (congrArg Except.ok sameBytes)

theorem native_image_matches_existing_input (p : Params) :
    Source.nativeEntryParameterImage (geometry p).launch .b64 layout (hostBytes p)=
      .ok (memory p).entryParameters :=
  Source.nativeEntryParameterImage_of_fn p.launch .b64 layout (hostBytes p)
    28 (parameterByte p) (native_bytes_match_existing_input p)

/-- The actual host-byte adapter yields exactly the original common launch.
It does not assert the device scores or create a second interpreter. -/
theorem native_source_launch_decoded (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (valid : (geometry p).structuralValidity) :
    Source.decodeNativeParameterSourceLaunch Kernels.MoERouting.Source.module parameterSymbols {}
      (geometry p) profile (memory p) initial (hostBytes p)=
      .ok (kernel p profile initial) := by
  exact Source.decodeNativeParameterSourceLaunch_of_checks
    Kernels.MoERouting.Source.module parameterSymbols {} ModuleAdmission.checked
    (geometry p) profile (memory p) initial (hostBytes p) (memory p).entryParameters
    (kernel p profile initial) ModuleAdmission.module_decoded
    (by simpa only [source_width,source_layout] using native_image_matches_existing_input p)
    (ModuleAdmission.source_launch_decoded p profile initial valid)

#print axioms source_layout
#print axioms source_width
#print axioms native_bytes_match_existing_input
#print axioms native_image_matches_existing_input
#print axioms native_source_launch_decoded
end MoERouting.NativeInput
