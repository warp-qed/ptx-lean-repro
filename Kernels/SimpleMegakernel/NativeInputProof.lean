import Frontend.NativeParameters
import Kernels.SimpleMegakernel.SourceLaunchProof

namespace SimpleMegakernel.Unified.NativeInput
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual little-endian host bytes for the three64-bit pointer arguments.
Source symbol relocations retain offsets0,8,16; no physical driver layout
uniqueness or compiler identity is claimed. -/
def hostBytes (p : Params) : List (BitVec 8) :=
  List.ofFn fun i : Fin 24=>
    bitBytes 8 (parameterPointer p (i.val/8)) ⟨i.val%8,by omega⟩

def layout : Source.ParameterLayout :=
  ⟨[⟨⟨"counter",".u64",64,1,false,8,none⟩,0⟩,
    ⟨⟨"x",".u64",64,1,false,8,none⟩,8⟩,
    ⟨⟨"y",".u64",64,1,false,8,none⟩,16⟩],24,8⟩

theorem source_layout : ModuleAdmission.checked.abi.layout=layout := rfl
#print axioms source_layout

theorem source_width : ModuleAdmission.checked.header.addressWidth=.b64 := rfl

#print axioms source_width

theorem native_bytes_match_existing_input (p : Params) :
    Source.nativeParameterBytes .b64 layout (hostBytes p)=
      .ok (List.ofFn (parameterByte p)) := by
  have slot (name : String) (offset : Nat) (bound : offset+8≤24) :
      Source.nativeParameterSlotWrites (hostBytes p)
        ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩=.ok [] := by
    exact Source.nativeParameterSlotWrites_integer (hostBytes p)
      ⟨⟨name,".u64",64,1,false,8,none⟩,offset⟩ (.unsigned .w64) (by cbv)
      ⟨.w64,Or.inr (Or.inl rfl)⟩
      (by simpa [hostBytes,Source.ParameterDecl.bytes] using bound)
  have a:=slot "counter" 0 (by decide)
  have b:=slot "x" 8 (by decide)
  have c:=slot "y" 16 (by decide)
  have checked : layout.slots.mapM (Source.nativeParameterSlotWrites (hostBytes p))=
      .ok [[],[],[]] := by
    simp only [layout,List.mapM_cons,List.mapM_nil,a,b,c,bind,Except.bind,pure,Except.pure]
  have converted:=Source.nativeParameterBytes_of_empty_writes .b64 layout (hostBytes p)
    [[],[],[]] (by decide) (by simp [hostBytes,layout]) checked rfl
  have sameBytes : ((hostBytes p).take 24).mapIdx (fun _ byte=>SymbolicByte.bits byte)=
      List.ofFn (parameterByte p) := by
    have length : (hostBytes p).length=24:=by simp [hostBytes]
    have retained : (hostBytes p).take 24=hostBytes p := by
      simpa only [length] using (List.take_length : (hostBytes p).take (hostBytes p).length=hostBytes p)
    rw [retained]
    apply List.ext_getElem
    · simp only [List.length_mapIdx,hostBytes,List.length_ofFn]
    · intro i first last
      simp only [List.getElem_mapIdx,hostBytes,List.getElem_ofFn,parameterByte,integerBytes]
  exact converted.trans (congrArg Except.ok sameBytes)


#print axioms native_bytes_match_existing_input

theorem native_image_matches_existing_input (p : Params) :
    Source.nativeEntryParameterImage geometry.launch .b64 layout (hostBytes p)=
      .ok (memory p).entryParameters := by
  exact Source.nativeEntryParameterImage_of_fn geometry.launch .b64 layout (hostBytes p)
    24 (parameterByte p) (native_bytes_match_existing_input p)

/-- Native input conversion reaches precisely the original common launch.
Every original Pre, interpreter event and consistency rule is retained. -/
theorem native_source_launch_decoded (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) :
    Source.decodeNativeParameterSourceLaunch Kernels.SimpleMegakernel.Source.module
      parameterSymbols {} geometry profile (memory p) initial (hostBytes p)=
      .ok (kernel p profile initial) := by
  exact Source.decodeNativeParameterSourceLaunch_of_checks
    Kernels.SimpleMegakernel.Source.module parameterSymbols {} ModuleAdmission.checked
    geometry profile (memory p) initial (hostBytes p) (memory p).entryParameters
    (kernel p profile initial) ModuleAdmission.module_decoded
    (by simpa only [source_width,source_layout] using native_image_matches_existing_input p)
    (ModuleAdmission.source_launch_decoded p profile initial)

theorem native_source_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) :
    ∃ launched : KernelLaunch,
      Source.decodeNativeParameterSourceLaunch Kernels.SimpleMegakernel.Source.module
        parameterSymbols {} geometry profile (memory p) initial (hostBytes p)=.ok launched ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  refine ⟨kernel p profile initial,native_source_launch_decoded p profile initial,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile initial pre e consistent complete
  · exact joint_nonvacuity p profile initial pre

theorem native_source_pre_satisfiable (profile : MachineProfile) :
    ∃ p initial,Pre p initial ∧
      Source.decodeNativeParameterSourceLaunch Kernels.SimpleMegakernel.Source.module
        parameterSymbols {} geometry profile (memory p) initial (hostBytes p)=
        .ok (kernel p profile initial) := by
  obtain ⟨p,initial,pre⟩:=pre_satisfiable
  exact ⟨p,initial,pre,native_source_launch_decoded p profile initial⟩

#print axioms native_source_launch_decoded
#print axioms native_source_correctness_and_nonvacuity
#print axioms native_source_pre_satisfiable
end SimpleMegakernel.Unified.NativeInput
