import Frontend.NativeParameters
import Frontend.NativeMemoryRules
import Kernels.Elementwise.SourceLaunchProof

namespace Elementwise.NativeInput
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual host words, before the finite-float input abstraction. Pointer,
length and floating arguments retain their source ABI offsets. -/
def hostByte (p : Params) (alphaWord betaWord : BitVec 32) (i : Fin 28) : BitVec 8 :=
  if hx : i.val<8 then bitBytes 8 p.x ⟨i.val,hx⟩
  else if hy : i.val<16 then bitBytes 8 p.y ⟨i.val-8,by omega⟩
  else if hn : i.val<20 then bitBytes 4 p.n ⟨i.val-16,by omega⟩
  else if ha : i.val<24 then bitBytes 4 alphaWord ⟨i.val-20,by omega⟩
  else bitBytes 4 betaWord ⟨i.val-24,by omega⟩

def hostBytes (p : Params) (alphaWord betaWord : BitVec 32) : List (BitVec 8) :=
  List.ofFn (hostByte p alphaWord betaWord)

def layout : Source.ParameterLayout :=
  ⟨[⟨⟨"x",".u64",64,1,false,8,none⟩,0⟩,
    ⟨⟨"y",".u64",64,1,false,8,none⟩,8⟩,
    ⟨⟨"n",".u32",32,1,false,4,none⟩,16⟩,
    ⟨⟨"alpha",".f32",32,1,false,4,none⟩,20⟩,
    ⟨⟨"beta",".f32",32,1,false,4,none⟩,24⟩],28,8⟩

theorem source_layout : ModuleAdmission.checked.abi.layout=layout := rfl
theorem source_width : ModuleAdmission.checked.header.addressWidth=.b64 := rfl

def floatPatches (offset : Nat) (value : ℚ) : List (Nat × SymbolicByte) :=
  (List.finRange 4).map fun i=>(offset+i.val,realBytes .f32 (value : ℝ) i)

theorem alpha_slice (p : Params) (alphaWord betaWord : BitVec 32) :
    Source.nativeParameterSlice (hostBytes p alphaWord betaWord) 20 4=
      .ok (List.ofFn (bitBytes 4 alphaWord)) := by rfl

theorem beta_slice (p : Params) (alphaWord betaWord : BitVec 32) :
    Source.nativeParameterSlice (hostBytes p alphaWord betaWord) 24 4=
      .ok (List.ofFn (bitBytes 4 betaWord)) := by rfl

theorem alpha_normalized (p : Params) (alphaWord betaWord : BitVec 32) (alpha : ℚ)
    (decoded : NativeFloatInput.decodeFinite .f32 alphaWord=some alpha) :
    Source.nativeFloatParameterWrites (hostBytes p alphaWord betaWord) .f32 20=
      .ok (floatPatches 20 alpha) := by
  apply Source.nativeFloatParameterWrites_of_slice (format:=.f32) (bytes:=bitBytes 4 alphaWord)
    (value:=alpha) (slice:=alpha_slice p alphaWord betaWord)
  change NativeFloatInput.decodeFinite .f32
    (EntryParameters.assembleLittleEndian 4 (bitBytes 4 alphaWord))=some alpha
  rw [EntryParameters.assembleLittleEndian_bitBytes]
  exact decoded

theorem beta_normalized (p : Params) (alphaWord betaWord : BitVec 32) (beta : ℚ)
    (decoded : NativeFloatInput.decodeFinite .f32 betaWord=some beta) :
    Source.nativeFloatParameterWrites (hostBytes p alphaWord betaWord) .f32 24=
      .ok (floatPatches 24 beta) := by
  apply Source.nativeFloatParameterWrites_of_slice (format:=.f32) (bytes:=bitBytes 4 betaWord)
    (value:=beta) (slice:=beta_slice p alphaWord betaWord)
  change NativeFloatInput.decodeFinite .f32
    (EntryParameters.assembleLittleEndian 4 (bitBytes 4 betaWord))=some beta
  rw [EntryParameters.assembleLittleEndian_bitBytes]
  exact decoded

private theorem one_float_slot (bytes : List (BitVec 8)) (name : String) (offset : Nat)
    (patches : List (Nat × SymbolicByte))
    (normalized : Source.nativeFloatParameterWrites bytes .f32 offset=.ok patches) :
    Source.nativeParameterSlotWrites bytes
      ⟨⟨name,".f32",32,1,false,4,none⟩,offset⟩=.ok patches := by
  have type : Source.sourceScalarType "f32"=.ok (.float .f32) := by cbv
  simp [Source.nativeParameterSlotWrites,type,FloatFormat.bytes,List.range_succ,
    normalized,bind,Except.bind,pure,Except.pure]

/-- Values are determined by the actual finite binary words. The hypotheses
are successful input decoding, not an expected-output or Oracle condition. -/
theorem native_bytes_match_existing_input (p : Params) (alphaWord betaWord : BitVec 32)
    (alpha beta : ℚ)
    (alphaDecoded : NativeFloatInput.decodeFinite .f32 alphaWord=some alpha)
    (betaDecoded : NativeFloatInput.decodeFinite .f32 betaWord=some beta) :
    Source.nativeParameterBytes .b64 layout (hostBytes p alphaWord betaWord)=
      .ok (List.ofFn (parameterByte p (alpha : ℝ) (beta : ℝ))) := by
  have x:=Source.nativeParameterSlotWrites_integer (hostBytes p alphaWord betaWord)
    ⟨⟨"x",".u64",64,1,false,8,none⟩,0⟩ (.unsigned .w64) (by cbv)
    ⟨.w64,Or.inr (Or.inl rfl)⟩ (by simp [hostBytes,Source.ParameterDecl.bytes])
  have y:=Source.nativeParameterSlotWrites_integer (hostBytes p alphaWord betaWord)
    ⟨⟨"y",".u64",64,1,false,8,none⟩,8⟩ (.unsigned .w64) (by cbv)
    ⟨.w64,Or.inr (Or.inl rfl)⟩ (by simp [hostBytes,Source.ParameterDecl.bytes])
  have n:=Source.nativeParameterSlotWrites_integer (hostBytes p alphaWord betaWord)
    ⟨⟨"n",".u32",32,1,false,4,none⟩,16⟩ (.unsigned .w32) (by cbv)
    ⟨.w32,Or.inr (Or.inl rfl)⟩ (by simp [hostBytes,Source.ParameterDecl.bytes])
  have a:=one_float_slot (hostBytes p alphaWord betaWord) "alpha" 20 (floatPatches 20 alpha)
    (alpha_normalized p alphaWord betaWord alpha alphaDecoded)
  have b:=one_float_slot (hostBytes p alphaWord betaWord) "beta" 24 (floatPatches 24 beta)
    (beta_normalized p alphaWord betaWord beta betaDecoded)
  have groups : layout.slots.mapM (Source.nativeParameterSlotWrites
      (hostBytes p alphaWord betaWord))=.ok [[],[],[],floatPatches 20 alpha,floatPatches 24 beta] := by
    simp only [layout,List.mapM_cons,List.mapM_nil,x,y,n,a,b,bind,Except.bind,pure,Except.pure]
  have normalized:=Source.nativeParameterBytes_of_patch_groups .b64 layout
    (hostBytes p alphaWord betaWord) [] [[],[],[],floatPatches 20 alpha,floatPatches 24 beta] []
    (by decide) (by simp [layout,hostBytes]) groups rfl
    (by change ([20,21,22,23,24,25,26,27] : List Nat).Nodup;decide)
  let output := ((hostBytes p alphaWord betaWord).take 28).mapIdx fun i byte=>
    (((floatPatches 20 alpha++floatPatches 24 beta).find? (fun entry=>entry.1==i)).map Prod.snd).getD
      (.bits byte)
  have length : output.length=28 := by simp [output,hostBytes]
  have distinct : ((floatPatches 20 alpha++floatPatches 24 beta).map Prod.fst).Nodup := by
    change ([20,21,22,23,24,25,26,27] : List Nat).Nodup
    decide
  have noPatch (offset : Nat) (early : offset<20) :
      (floatPatches 20 alpha++floatPatches 24 beta).find? (fun item=>item.1==offset)=none := by
    apply List.find?_eq_none.mpr
    intro item member matching
    have key : item.1=offset:=eq_of_beq matching
    rcases List.mem_append.mp member with left | right
    · obtain ⟨j,_,same⟩:=List.mem_map.mp left
      have positionEq:=congrArg Prod.fst same
      change 20+j.val=item.1 at positionEq
      omega
    · obtain ⟨j,_,same⟩:=List.mem_map.mp right
      have positionEq:=congrArg Prod.fst same
      change 24+j.val=item.1 at positionEq
      omega
  have each (i : Fin 28) : output[i.val]?=
      some (parameterByte p (alpha : ℝ) (beta : ℝ) i) := by
    have raw : ((hostBytes p alphaWord betaWord).take 28)[i.val]?=
        some (hostByte p alphaWord betaWord i) := by
      have bound : i.val<((hostBytes p alphaWord betaWord).take 28).length := by
        simpa only [hostBytes,List.length_take,List.length_ofFn,Nat.min_self] using i.isLt
      rw [List.getElem?_eq_getElem bound]
      simp only [List.getElem_take,hostBytes,List.getElem_ofFn]
    simp only [output,List.getElem?_mapIdx,raw,Option.map_some]
    by_cases early : i.val<20
    · rw [noPatch i.val early]
      by_cases hx : i.val<8
      · simp [hostByte,parameterByte,integerBytes,hx]
      · by_cases hy : i.val<16
        · simp [hostByte,parameterByte,integerBytes,hx,hy]
        · simp [hostByte,parameterByte,integerBytes,hx,hy,early]
    · have hx : ¬i.val<8 := by omega
      have hy : ¬i.val<16 := by omega
      by_cases alphaSlot : i.val<24
      · let j : Fin 4:=⟨i.val-20,by omega⟩
        have key : 20+j.val=i.val := by dsimp [j];omega
        have member : (i.val,realBytes .f32 (alpha : ℝ) j)∈
            floatPatches 20 alpha++floatPatches 24 beta := by
          apply List.mem_append.mpr
          apply Or.inl
          exact List.mem_map.mpr ⟨j,List.mem_finRange j,
            congrArg (fun key=>(key,realBytes .f32 (alpha : ℝ) j)) key⟩
        rw [Source.find_native_input_write _ _ _ distinct member]
        simp [parameterByte,hx,hy,early,alphaSlot,j] <;> rfl
      · let j : Fin 4:=⟨i.val-24,by have :=i.isLt;omega⟩
        have key : 24+j.val=i.val := by dsimp [j];omega
        have member : (i.val,realBytes .f32 (beta : ℝ) j)∈
            floatPatches 20 alpha++floatPatches 24 beta := by
          apply List.mem_append.mpr
          apply Or.inr
          exact List.mem_map.mpr ⟨j,List.mem_finRange j,
            congrArg (fun key=>(key,realBytes .f32 (beta : ℝ) j)) key⟩
        rw [Source.find_native_input_write _ _ _ distinct member]
        simp [parameterByte,hx,hy,early,alphaSlot,j] <;> rfl
  have sameBytes : output=List.ofFn (parameterByte p (alpha : ℝ) (beta : ℝ)) := by
    apply List.ext_getElem
    · simp only [length,List.length_ofFn]
    · intro i first last
      have same:=each ⟨i,by simpa only [List.length_ofFn] using last⟩
      rw [List.getElem?_eq_getElem first] at same
      simpa only [List.getElem_ofFn] using Option.some.inj same
  have checked : Source.nativeParameterBytes .b64 layout (hostBytes p alphaWord betaWord)=
      .ok output := by
    simpa only [output,layout,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil] using normalized
  exact checked.trans (congrArg Except.ok sameBytes)

theorem native_image_matches_existing_input (p : Params) (initial : InitialMemory)
    (x : Fin p.n.toNat → ℝ) (alphaWord betaWord : BitVec 32) (alpha beta : ℚ)
    (pre : Pre p initial x (alpha : ℝ) (beta : ℝ))
    (alphaDecoded : NativeFloatInput.decodeFinite .f32 alphaWord=some alpha)
    (betaDecoded : NativeFloatInput.decodeFinite .f32 betaWord=some beta) :
    Source.nativeEntryParameterImage p.launch .b64 layout (hostBytes p alphaWord betaWord)=
      .ok (memory (initial:=initial) p).entryParameters := by
  have normalized:=Source.nativeEntryParameterImage_of_fn p.launch .b64 layout
    (hostBytes p alphaWord betaWord) 28 (parameterByte p (alpha : ℝ) (beta : ℝ))
    (native_bytes_match_existing_input p alphaWord betaWord alpha beta alphaDecoded betaDecoded)
  have bytes : (fun i : Fin 28=>initial ⟨2,i.val⟩)=
      parameterByte p (alpha : ℝ) (beta : ℝ) := funext pre.parameterBytes
  change Source.nativeEntryParameterImage p.launch .b64 layout (hostBytes p alphaWord betaWord)=
    Except.ok (EntryParameters.imageOfBytes p.launch 28 (fun i=>initial ⟨2,i.val⟩))
  rw [bytes]
  exact normalized

theorem native_source_launch_decoded (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (x : Fin p.n.toNat → ℝ)
    (alphaWord betaWord : BitVec 32) (alpha beta : ℚ)
    (pre : Pre p initial x (alpha : ℝ) (beta : ℝ))
    (alphaDecoded : NativeFloatInput.decodeFinite .f32 alphaWord=some alpha)
    (betaDecoded : NativeFloatInput.decodeFinite .f32 betaWord=some beta) :
    Source.decodeNativeParameterSourceLaunch Kernels.Elementwise.Source.module
      parameterSymbols {} (geometry p) profile (memory (initial:=initial) p) initial
      (hostBytes p alphaWord betaWord)=.ok (kernel p profile initial) := by
  exact Source.decodeNativeParameterSourceLaunch_of_checks
    Kernels.Elementwise.Source.module parameterSymbols {} ModuleAdmission.checked
    (geometry p) profile (memory (initial:=initial) p) initial (hostBytes p alphaWord betaWord)
    (memory (initial:=initial) p).entryParameters (kernel p profile initial)
    ModuleAdmission.module_decoded
    (by simpa only [source_layout,source_width,geometry] using
      native_image_matches_existing_input p initial x alphaWord betaWord alpha beta pre alphaDecoded betaDecoded)
    (ModuleAdmission.source_launch_decoded p profile initial pre.geometry)

#print axioms native_bytes_match_existing_input
#print axioms native_source_launch_decoded

end
end Elementwise.NativeInput
