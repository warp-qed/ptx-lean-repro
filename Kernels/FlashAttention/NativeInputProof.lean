import Frontend.NativeParameters
import Frontend.NativeMemoryRules
import Kernels.FlashAttention.SourceLaunchProof
namespace FlashAttention.NativeInput
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Scale is the actual finite host value used by ex2. The original
mathematical alpha equals Scale*log2,not an ideal rounded log2e literal. -/
def desiredAlpha (scale : ℚ) : ℝ:=(scale : ℝ)*Real.log 2

theorem desired_alpha_div_log (scale : ℚ) : desiredAlpha scale/Real.log 2=(scale : ℝ) := by
  have nonzero : Real.log (2 : ℝ)≠0:=ne_of_gt (Real.log_pos (by norm_num))
  exact mul_div_cancel_right₀ _ nonzero

def hostByte (p : Params) (scaleWord : BitVec 32) (i : Fin 48) : BitVec 8:=
  if h : i.val<8 then bitBytes 8 p.q ⟨i.val,h⟩
  else if h : i.val<16 then bitBytes 8 p.k ⟨i.val-8,by omega⟩
  else if h : i.val<24 then bitBytes 8 p.v ⟨i.val-16,by omega⟩
  else if h : i.val<32 then bitBytes 8 p.o ⟨i.val-24,by omega⟩
  else if h : i.val<36 then bitBytes 4 p.m ⟨i.val-32,by omega⟩
  else if h : i.val<40 then bitBytes 4 p.n ⟨i.val-36,by omega⟩
  else if h : i.val<44 then bitBytes 4 p.d ⟨i.val-40,by omega⟩
  else bitBytes 4 scaleWord ⟨i.val-44,by omega⟩
def hostBytes (p : Params) (scaleWord : BitVec 32) : List (BitVec 8):=List.ofFn (hostByte p scaleWord)

def layout : Source.ParameterLayout:=
  ⟨[⟨⟨"Q",".u64",64,1,false,8,none⟩,0⟩,⟨⟨"K",".u64",64,1,false,8,none⟩,8⟩,
    ⟨⟨"V",".u64",64,1,false,8,none⟩,16⟩,⟨⟨"O",".u64",64,1,false,8,none⟩,24⟩,
    ⟨⟨"M",".u32",32,1,false,4,none⟩,32⟩,⟨⟨"N",".u32",32,1,false,4,none⟩,36⟩,
    ⟨⟨"D",".u32",32,1,false,4,none⟩,40⟩,⟨⟨"Scale",".f32",32,1,false,4,none⟩,44⟩],48,8⟩
theorem source_layout : ModuleAdmission.checked.abi.layout=layout:=rfl
theorem source_width : ModuleAdmission.checked.header.addressWidth=.b64:=rfl

def floatPatches (scale : ℚ) : List (Nat × SymbolicByte):=
  (List.finRange 4).map fun i=>(44+i.val,realBytes .f32 (scale : ℝ) i)

theorem scale_slice (p : Params) (word : BitVec 32) :
    Source.nativeParameterSlice (hostBytes p word) 44 4=.ok (List.ofFn (bitBytes 4 word)) := by rfl

theorem scale_normalized (p : Params) (word : BitVec 32) (scale : ℚ)
    (decoded : NativeFloatInput.decodeFinite .f32 word=some scale) :
    Source.nativeFloatParameterWrites (hostBytes p word) .f32 44=.ok (floatPatches scale) := by
  apply Source.nativeFloatParameterWrites_of_slice (format:=.f32) (bytes:=bitBytes 4 word)
    (value:=scale) (slice:=scale_slice p word)
  change NativeFloatInput.decodeFinite .f32
    (EntryParameters.assembleLittleEndian 4 (bitBytes 4 word))=some scale
  rw [EntryParameters.assembleLittleEndian_bitBytes]
  exact decoded

theorem native_bytes_match_existing_input (p : Params) (word : BitVec 32) (scale : ℚ)
    (decoded : NativeFloatInput.decodeFinite .f32 word=some scale) :
    Source.nativeParameterBytes .b64 layout (hostBytes p word)=
      .ok (List.ofFn (parameterByte p (desiredAlpha scale))) := by
  have pointerSlot (name : String) (offset : Nat) (bound : offset+8≤48) :
      Source.nativeParameterSlotWrites (hostBytes p word)
        ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩=.ok [] := by
    exact Source.nativeParameterSlotWrites_integer (hostBytes p word) _ (.unsigned .w64) (by cbv)
      ⟨.w64,Or.inr (Or.inl rfl)⟩ (by simpa [hostBytes,Source.ParameterDecl.bytes] using bound)
  have dimensionSlot (name : String) (offset : Nat) (bound : offset+4≤48) :
      Source.nativeParameterSlotWrites (hostBytes p word)
        ⟨⟨name,".u32",32,1,false,4,none⟩,offset⟩=.ok [] := by
    exact Source.nativeParameterSlotWrites_integer (hostBytes p word) _ (.unsigned .w32) (by cbv)
      ⟨.w32,Or.inr (Or.inl rfl)⟩ (by simpa [hostBytes,Source.ParameterDecl.bytes] using bound)
  have a:=pointerSlot "Q" 0 (by decide)
  have b:=pointerSlot "K" 8 (by decide)
  have c:=pointerSlot "V" 16 (by decide)
  have d:=pointerSlot "O" 24 (by decide)
  have m:=dimensionSlot "M" 32 (by decide)
  have n:=dimensionSlot "N" 36 (by decide)
  have k:=dimensionSlot "D" 40 (by decide)
  have f : Source.nativeParameterSlotWrites (hostBytes p word)
      ⟨⟨"Scale",".f32",32,1,false,4,none⟩,44⟩=.ok (floatPatches scale) := by
    have type : Source.sourceScalarType "f32"=.ok (.float .f32) := by cbv
    simp [Source.nativeParameterSlotWrites,type,FloatFormat.bytes,List.range_succ,
      scale_normalized p word scale decoded,bind,Except.bind,pure,Except.pure]
  have groups : layout.slots.mapM (Source.nativeParameterSlotWrites (hostBytes p word))=
      .ok [[],[],[],[],[],[],[],floatPatches scale] := by
    simp only [layout,List.mapM_cons,List.mapM_nil,a,b,c,d,m,n,k,f,bind,Except.bind,pure,Except.pure]
  have normalized:=Source.nativeParameterBytes_of_patch_groups .b64 layout (hostBytes p word) []
    [[],[],[],[],[],[],[],floatPatches scale] [] (by decide) (by simp [layout,hostBytes]) groups rfl
    (by change ([44,45,46,47] : List Nat).Nodup;decide)
  let output:=((hostBytes p word).take 48).mapIdx fun i byte=>
    (((floatPatches scale).find? (fun entry=>entry.1==i)).map Prod.snd).getD (.bits byte)
  have length : output.length=48 := by simp [output,hostBytes]
  have distinct : ((floatPatches scale).map Prod.fst).Nodup := by
    change ([44,45,46,47] : List Nat).Nodup;decide
  have noPatch (offset : Nat) (early : offset<44) :
      (floatPatches scale).find? (fun item=>item.1==offset)=none := by
    apply List.find?_eq_none.mpr
    intro item member matching
    have key : item.1=offset:=eq_of_beq matching
    obtain ⟨j,_,same⟩:=List.mem_map.mp member
    have position:=congrArg Prod.fst same
    change 44+j.val=item.1 at position
    omega
  have each (i : Fin 48) : output[i.val]?=some (parameterByte p (desiredAlpha scale) i) := by
    have raw : ((hostBytes p word).take 48)[i.val]?=some (hostByte p word i) := by
      have bound : i.val<((hostBytes p word).take 48).length := by
        simpa only [hostBytes,List.length_take,List.length_ofFn,Nat.min_self] using i.isLt
      rw [List.getElem?_eq_getElem bound]
      simp only [List.getElem_take,hostBytes,List.getElem_ofFn]
    simp only [output,List.getElem?_mapIdx,raw,Option.map_some]
    by_cases early : i.val<44
    · rw [noPatch i.val early]
      have point : ∀ index : Fin 44,
          SymbolicByte.bits (hostByte p word ⟨index.val,by omega⟩)=
            parameterByte p (desiredAlpha scale) ⟨index.val,by omega⟩ := by
        intro index;fin_cases index <;> rfl
      exact congrArg some (point ⟨i.val,early⟩)
    · let j : Fin 4:=⟨i.val-44,by have :=i.isLt;omega⟩
      have key : 44+j.val=i.val := by dsimp [j];omega
      have member : (i.val,realBytes .f32 (scale : ℝ) j)∈floatPatches scale :=
        List.mem_map.mpr ⟨j,List.mem_finRange j,
          congrArg (fun key=>(key,realBytes .f32 (scale : ℝ) j)) key⟩
      rw [Source.find_native_input_write _ _ _ distinct member]
      have a : ¬i.val<8:=by omega
      have b : ¬i.val<16:=by omega
      have c : ¬i.val<24:=by omega
      have d : ¬i.val<32:=by omega
      have m : ¬i.val<36:=by omega
      have n : ¬i.val<40:=by omega
      simp [parameterByte,a,b,c,d,m,n,early,desired_alpha_div_log,j] <;> rfl
  have same : output=List.ofFn (parameterByte p (desiredAlpha scale)) := by
    apply List.ext_getElem
    · simp only [length,List.length_ofFn]
    · intro i first last
      have actual:=each ⟨i,by simpa only [List.length_ofFn] using last⟩
      rw [List.getElem?_eq_getElem first] at actual
      simpa only [List.getElem_ofFn] using Option.some.inj actual
  have checked : Source.nativeParameterBytes .b64 layout (hostBytes p word)=.ok output := by
    simpa only [output,layout,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil] using normalized
  exact checked.trans (congrArg Except.ok same)

theorem native_image_matches_existing_input (p : Params) (initial : InitialMemory)
    (word : BitVec 32) (scale : ℚ) (decoded : NativeFloatInput.decodeFinite .f32 word=some scale)
    (parameters : ∀ i : Fin 48,initial ⟨4,i.val⟩=parameterByte p (desiredAlpha scale) i) :
    Source.nativeEntryParameterImage p.launch .b64 layout (hostBytes p word)=
      .ok (memory (initial:=initial) p).entryParameters := by
  have normalized:=Source.nativeEntryParameterImage_of_fn p.launch .b64 layout (hostBytes p word)
    48 (parameterByte p (desiredAlpha scale)) (native_bytes_match_existing_input p word scale decoded)
  have bytes : (fun i : Fin 48=>initial ⟨4,i.val⟩)=parameterByte p (desiredAlpha scale):=funext parameters
  change Source.nativeEntryParameterImage p.launch .b64 layout (hostBytes p word)=
    .ok (EntryParameters.imageOfBytes p.launch 48 (fun i=>initial ⟨4,i.val⟩))
  rw [bytes]
  exact normalized

theorem native_source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (word : BitVec 32) (scale : ℚ) (decoded : NativeFloatInput.decodeFinite .f32 word=some scale)
    (parameters : ∀ i : Fin 48,initial ⟨4,i.val⟩=parameterByte p (desiredAlpha scale) i)
    (valid : (geometry p).structuralValidity) :
    Source.decodeNativeParameterSourceLaunch Kernels.FlashAttention.Source.module parameterSymbols {}
      (geometry p) profile (memory (initial:=initial) p) initial (hostBytes p word)=
      .ok (kernel p profile initial) := by
  exact Source.decodeNativeParameterSourceLaunch_of_checks
    Kernels.FlashAttention.Source.module parameterSymbols {} ModuleAdmission.checked
    (geometry p) profile (memory (initial:=initial) p) initial (hostBytes p word)
    (memory (initial:=initial) p).entryParameters (kernel p profile initial) ModuleAdmission.module_decoded
    (by simpa only [source_layout,source_width,geometry] using
      native_image_matches_existing_input p initial word scale decoded parameters)
    (ModuleAdmission.source_launch_decoded p profile initial valid)

#print axioms desired_alpha_div_log
#print axioms native_bytes_match_existing_input
#print axioms native_source_launch_decoded
end
end FlashAttention.NativeInput
