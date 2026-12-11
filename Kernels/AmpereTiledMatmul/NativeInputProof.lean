import Frontend.NativeParameters
import Kernels.AmpereTiledMatmul.SourceLaunchProof

namespace AmpereTiledMatmul.NativeInput
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- The six original parameter words at their actual source ABI offsets.
Only host input bytes are constructed, never matrix outputs or Oracle answers. -/
def hostByte (p : Params) (i : Fin 36) : BitVec 8 :=
  if ha : i.val<8 then bitBytes 8 p.a ⟨i.val,ha⟩
  else if hb : i.val<16 then bitBytes 8 p.b ⟨i.val-8,by omega⟩
  else if hc : i.val<24 then bitBytes 8 p.c ⟨i.val-16,by omega⟩
  else if hm : i.val<28 then bitBytes 4 p.m ⟨i.val-24,by omega⟩
  else if hn : i.val<32 then bitBytes 4 p.n ⟨i.val-28,by omega⟩
  else bitBytes 4 p.k ⟨i.val-32,by omega⟩

def hostBytes (p : Params) : List (BitVec 8) := List.ofFn (hostByte p)

def layout : Source.ParameterLayout :=
  ⟨[⟨⟨"A",".u64",64,1,false,8,none⟩,0⟩,
    ⟨⟨"B",".u64",64,1,false,8,none⟩,8⟩,
    ⟨⟨"C",".u64",64,1,false,8,none⟩,16⟩,
    ⟨⟨"M",".u32",32,1,false,4,none⟩,24⟩,
    ⟨⟨"N",".u32",32,1,false,4,none⟩,28⟩,
    ⟨⟨"K",".u32",32,1,false,4,none⟩,32⟩],36,8⟩

theorem source_layout : ModuleAdmission.checked.abi.layout=layout := rfl
theorem source_width : ModuleAdmission.checked.header.addressWidth=.b64 := rfl

theorem host_byte_matches (p : Params) (i : Fin 36) :
    SymbolicByte.bits (hostByte p i)=parameterByte p i := by
  unfold hostByte parameterByte
  repeat' first | rfl | split

theorem native_bytes_match_existing_input (p : Params) :
    Source.nativeParameterBytes .b64 layout (hostBytes p)=
      .ok (List.ofFn (parameterByte p)) := by
  have pointerSlot (name : String) (offset : Nat) (bound : offset+8≤36) :
      Source.nativeParameterSlotWrites (hostBytes p)
        ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩=.ok [] :=
    Source.nativeParameterSlotWrites_integer (hostBytes p)
      ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩ (.unsigned .w64) (by cbv)
      ⟨.w64,Or.inr (Or.inl rfl)⟩ (by simpa [hostBytes,Source.ParameterDecl.bytes] using bound)
  have dimensionSlot (name : String) (offset : Nat) (bound : offset+4≤36) :
      Source.nativeParameterSlotWrites (hostBytes p)
        ⟨⟨name,".u32",32,1,false,4,none⟩,offset⟩=.ok [] :=
    Source.nativeParameterSlotWrites_integer (hostBytes p)
      ⟨⟨name,".u32",32,1,false,4,none⟩,offset⟩ (.unsigned .w32) (by cbv)
      ⟨.w32,Or.inr (Or.inl rfl)⟩ (by simpa [hostBytes,Source.ParameterDecl.bytes] using bound)
  have a:=pointerSlot "A" 0 (by decide)
  have b:=pointerSlot "B" 8 (by decide)
  have c:=pointerSlot "C" 16 (by decide)
  have m:=dimensionSlot "M" 24 (by decide)
  have n:=dimensionSlot "N" 28 (by decide)
  have k:=dimensionSlot "K" 32 (by decide)
  have checked : layout.slots.mapM (Source.nativeParameterSlotWrites (hostBytes p))=
      .ok [[],[],[],[],[],[]] := by
    simp only [layout,List.mapM_cons,List.mapM_nil,a,b,c,m,n,k,bind,Except.bind,pure,Except.pure]
  have converted:=Source.nativeParameterBytes_of_empty_writes .b64 layout (hostBytes p)
    [[],[],[],[],[],[]] (by decide) (by simp [layout,hostBytes]) checked rfl
  have retained : (hostBytes p).take 36=hostBytes p := by
    simpa only [hostBytes,List.length_ofFn] using
      (List.take_length : (hostBytes p).take (hostBytes p).length=hostBytes p)
  have same : ((hostBytes p).take 36).mapIdx (fun _ byte=>SymbolicByte.bits byte)=
      List.ofFn (parameterByte p) := by
    rw [retained]
    apply List.ext_getElem
    · simp only [List.length_mapIdx,hostBytes,List.length_ofFn]
    · intro i first last
      simpa only [List.getElem_mapIdx,hostBytes,List.getElem_ofFn] using
        host_byte_matches p ⟨i,by simpa only [List.length_ofFn] using last⟩
  exact converted.trans (congrArg Except.ok same)

theorem native_image_matches_existing_input (p : Params) :
    Source.nativeEntryParameterImage p.launch .b64 layout (hostBytes p)=
      .ok (memory p).entryParameters :=
  Source.nativeEntryParameterImage_of_fn p.launch .b64 layout (hostBytes p) 36
    (parameterByte p) (native_bytes_match_existing_input p)

theorem native_source_launch_decoded (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (valid : (geometry p).structuralValidity) :
    Source.decodeNativeParameterSourceLaunch Kernels.AmpereTiledMatmul.Source.module
      parameterSymbols ⟨some .f16⟩ (geometry p) profile (memory p) initial (hostBytes p)=
      .ok (kernel p profile initial) := by
  exact Source.decodeNativeParameterSourceLaunch_of_checks
    Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩ ModuleAdmission.checked
    (geometry p) profile (memory p) initial (hostBytes p) (memory p).entryParameters
    (kernel p profile initial) ModuleAdmission.module_decoded
    (by simpa only [source_layout,source_width,geometry] using native_image_matches_existing_input p)
    (ModuleAdmission.source_launch_decoded p profile initial valid)

#print axioms native_bytes_match_existing_input
#print axioms native_source_launch_decoded
end AmpereTiledMatmul.NativeInput
