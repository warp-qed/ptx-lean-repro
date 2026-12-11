import Frontend.NativeParameters
import Kernels.MoEExperts.SourceLaunchProof
namespace MoEExperts.NativeInput
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Six pointer fields and N/D/H in the actual60byte source ABI.
Host arguments are fixed bytes; no data/Oracle/output premise is present. -/
def hostByte (p : Params) (i : Fin 60) : BitVec 8 :=
  if before : i.val<48 then
    bitBytes 8 (parameterPointer p ⟨i.val/8,by omega⟩) ⟨i.val%8,by omega⟩
  else if afterN : i.val<52 then bitBytes 4 p.arena.n ⟨i.val-48,by omega⟩
  else if afterD : i.val<56 then bitBytes 4 p.arena.d ⟨i.val-52,by omega⟩
  else bitBytes 4 p.arena.h ⟨i.val-56,by omega⟩

def hostBytes (p : Params) : List (BitVec 8) := List.ofFn (hostByte p)
def layout : Source.ParameterLayout :=
  ⟨[⟨⟨"Route",".u64",64,1,false,8,none⟩,0⟩,
    ⟨⟨"X",".u64",64,1,false,8,none⟩,8⟩,
    ⟨⟨"W0",".u64",64,1,false,8,none⟩,16⟩,
    ⟨⟨"W1",".u64",64,1,false,8,none⟩,24⟩,
    ⟨⟨"E0",".u64",64,1,false,8,none⟩,32⟩,
    ⟨⟨"E1",".u64",64,1,false,8,none⟩,40⟩,
    ⟨⟨"N",".u32",32,1,false,4,none⟩,48⟩,
    ⟨⟨"D",".u32",32,1,false,4,none⟩,52⟩,
    ⟨⟨"H",".u32",32,1,false,4,none⟩,56⟩],60,8⟩

theorem source_layout : ModuleAdmission.checked.abi.layout=layout := rfl
theorem source_width : ModuleAdmission.checked.header.addressWidth=.b64 := rfl

theorem native_bytes_match_existing_input (p : Params) :
    Source.nativeParameterBytes .b64 layout (hostBytes p)=
      .ok (List.ofFn (parameterByte p)) := by
  have integerSlot (name : String) (width : IntegerWidth) (offset : Nat)
      (supported : width=.w32 ∨ width=.w64)
      (bound : offset+width.bits/8≤60) :
      Source.nativeParameterSlotWrites (hostBytes p)
        ⟨⟨name,if width=.w64 then ".u64" else ".u32",width.bits,1,false,width.bits/8,none⟩,offset⟩=.ok [] := by
    rcases supported with rfl | rfl
    all_goals
      exact Source.nativeParameterSlotWrites_integer (hostBytes p) _ (.unsigned _) (by cbv)
        ⟨_,Or.inr (Or.inl rfl)⟩ (by simpa [hostBytes,Source.ParameterDecl.bytes,IntegerWidth.bits] using bound)
  have s0:=integerSlot "Route" .w64 0 (Or.inr rfl) (by decide)
  have s1:=integerSlot "X" .w64 8 (Or.inr rfl) (by decide)
  have s2:=integerSlot "W0" .w64 16 (Or.inr rfl) (by decide)
  have s3:=integerSlot "W1" .w64 24 (Or.inr rfl) (by decide)
  have s4:=integerSlot "E0" .w64 32 (Or.inr rfl) (by decide)
  have s5:=integerSlot "E1" .w64 40 (Or.inr rfl) (by decide)
  have s6:=integerSlot "N" .w32 48 (Or.inl rfl) (by decide)
  have s7:=integerSlot "D" .w32 52 (Or.inl rfl) (by decide)
  have s8:=integerSlot "H" .w32 56 (Or.inl rfl) (by decide)
  simp [IntegerWidth.bits] at s0 s1 s2 s3 s4 s5 s6 s7 s8
  have groups : layout.slots.mapM (Source.nativeParameterSlotWrites (hostBytes p))=
      .ok [[],[],[],[],[],[],[],[],[]] := by
    simp only [layout,List.mapM_cons,List.mapM_nil,s0,s1,s2,s3,s4,s5,s6,s7,s8,bind,Except.bind,pure,Except.pure]
  have converted:=Source.nativeParameterBytes_of_empty_writes .b64 layout (hostBytes p)
    [[],[],[],[],[],[],[],[],[]] (by decide) (by simp [hostBytes,layout]) groups rfl
  have sameBytes : ((hostBytes p).take 60).mapIdx (fun _ byte=>SymbolicByte.bits byte)=
      List.ofFn (parameterByte p) := by
    have length : (hostBytes p).length=60 := by simp [hostBytes]
    have retained : (hostBytes p).take 60=hostBytes p := by
      simpa only [length] using (List.take_length : (hostBytes p).take (hostBytes p).length=hostBytes p)
    rw [retained]
    apply List.ext_getElem
    · simp only [List.length_mapIdx,hostBytes,List.length_ofFn]
    · intro index first last
      have bound : index<60 := by simpa [hostBytes] using last
      simp only [List.getElem_mapIdx,hostBytes,List.getElem_ofFn]
      have point : ∀ i : Fin 60,SymbolicByte.bits (hostByte p i)=parameterByte p i := by
        intro i
        fin_cases i <;> rfl
      exact point ⟨index,bound⟩
  exact converted.trans (congrArg Except.ok sameBytes)

theorem native_image_matches_existing_input (p : Params) :
    Source.nativeEntryParameterImage (geometry p).launch .b64 layout (hostBytes p)=
      .ok (memory p).entryParameters :=
  Source.nativeEntryParameterImage_of_fn p.launch .b64 layout (hostBytes p)
    60 (parameterByte p) (native_bytes_match_existing_input p)

/-- The actual host-byte adapter yields exactly the original common launch.
It does not assert the device inputs or create a second interpreter. -/
theorem native_source_launch_decoded (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (valid : (geometry p).structuralValidity) :
    Source.decodeNativeParameterSourceLaunch Kernels.MoEExperts.Source.module parameterSymbols {}
      (geometry p) profile (memory p) initial (hostBytes p)=
      .ok (kernel p profile initial) := by
  exact Source.decodeNativeParameterSourceLaunch_of_checks
    Kernels.MoEExperts.Source.module parameterSymbols {} ModuleAdmission.checked
    (geometry p) profile (memory p) initial (hostBytes p) (memory p).entryParameters
    (kernel p profile initial) ModuleAdmission.module_decoded
    (by simpa only [source_width,source_layout] using native_image_matches_existing_input p)
    (ModuleAdmission.source_launch_decoded p profile initial valid)

#print axioms source_layout
#print axioms source_width
#print axioms native_bytes_match_existing_input
#print axioms native_image_matches_existing_input
#print axioms native_source_launch_decoded
end MoEExperts.NativeInput
