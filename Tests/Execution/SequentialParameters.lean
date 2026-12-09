import Common.PTX.Composition.Sequential
namespace PTX.Model.Tests.SequentialParameters

def geometry : LaunchGeometry:=⟨⟨0,2⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def aliasWindow : AddressWindow:=
  ⟨.launch geometry.launch,.generic,4096,1,by decide,by decide,.kernelParam 0 2⟩
def layout (address : ByteAddress) : Option PhysicalByte:=
  if address=⟨.global 0,4096⟩ ∨ address=⟨.kernelParam 0 2,0⟩ then some ⟨7,0⟩
  else if address=⟨.global 0,8192⟩ then some ⟨8,0⟩ else none
def privateInput : InitialMemory:=fun _=>.bits 7
def predecessorOutput : InitialMemory:=fun _=>.bits 3
def memory : MemoryEnvironment:=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b32,.b64⟩,[aliasWindow]⟩,layout,
    EntryParameters.imageOfBytes geometry.launch 1 (fun _=>.bits 7)⟩
def stage : SequentialStage:=⟨[⟨none,.scalar .exit⟩],geometry,{ signedDivisionRounding:=.towardZero },memory,privateInput⟩

theorem launch_parameter_with_global_alias_keeps_fresh_host_initialization :
    (stage.launch predecessorOutput).initial ⟨7,0⟩=.bits 7 ∧
    stage.memory.entryParameters ⟨.kernelParam 0 2,0⟩=some (.bits 7) := by
  constructor
  · exact stage.input_parameter predecessorOutput ⟨7,0⟩ ⟨0,by decide⟩
  · rfl

theorem ordinary_persistent_global_byte_keeps_predecessor_value :
    (stage.launch predecessorOutput).initial ⟨8,0⟩=.bits 3 := by
  apply stage.input_global predecessorOutput 0 8192 ⟨8,0⟩ (by decide)
  rintro ⟨offset,resolved⟩
  change layout ⟨.kernelParam 0 2,offset⟩=some ⟨8,0⟩ at resolved
  simp only [layout] at resolved
  split at resolved
  · cases resolved
  · split at resolved <;> cases resolved
    all_goals simp_all

theorem alias_window_classifies_the_actual_fixed_parameter_object :
    stage.memory.addressing.entryParameterAddress (stage.geometry.threadId
      ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
        ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩)
      .global 4096=.ok (some ⟨.kernelParam 0 2,0⟩) := by decide

#print axioms launch_parameter_with_global_alias_keeps_fresh_host_initialization
#print axioms ordinary_persistent_global_byte_keeps_predecessor_value
#print axioms alias_window_classifies_the_actual_fixed_parameter_object
end PTX.Model.Tests.SequentialParameters
