import Tests.Frontend.NativeMemory
import Frontend.NativeGenericLaunch

namespace PTX.Model.Tests.NativeGenericMemory
open PTX.Model.Source
noncomputable section

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨2,1,1⟩,⟨1,1,1⟩⟩
def input : NativeGenericGlobalBuffer :=
  ⟨4096,NativeMemory.globalBuffer.bytes,NativeMemory.globalBuffer.fields⟩

theorem actual_generic_buffer_classified :
    checkNativeGenericGlobalBuffer NativeMemory.environment geometry input=
      .ok NativeMemory.globalBuffer := by
  rfl

/-- Existing actual finite-float normalization and physical initialization
remain exactly the same after generic classification. -/
theorem actual_generic_bytes_initialize_original_image (base : InitialMemory) :
    initializeNativeGenericGlobalInputs NativeMemory.environment geometry base [input]=
      .ok (NativeMemory.initialized base) := by
  apply initializeNativeGenericGlobalInputs_of_checks NativeMemory.environment geometry base
    (NativeMemory.initialized base) [input] [NativeMemory.globalBuffer]
  · simp [actual_generic_buffer_classified]
  · exact NativeMemory.actual_initial_memory_constructed base

def secondThread : ThreadId := ⟨⟨⟨0,0,0⟩,0⟩,0,1⟩
def owner : CTAId := ⟨⟨0,0,0⟩,0⟩

def secondThreadWindow : AddressWindow :=
  ⟨.thread secondThread,.generic,4096,8,by decide,by decide,.local secondThread⟩

def crossedWindow : AddressWindow :=
  ⟨.device 0,.generic,4100,4,by decide,by decide,.shared owner⟩

def constantWindow : AddressWindow :=
  ⟨.device 0,.generic,4096,8,by decide,by decide,.constant 0⟩

def parameterWindow : AddressWindow :=
  ⟨.launch ⟨0,0⟩,.generic,4096,8,by decide,by decide,.kernelParam 0 0⟩

def withWindows (windows : List AddressWindow) : MemoryEnvironment :=
  {NativeMemory.environment with
    addressing := {NativeMemory.environment.addressing with windows:=windows}}

/-- The FIRST thread sees global;the SECOND thread sees local.
Checking only a representative/first thread would incorrectly accept. -/
theorem second_thread_shadow_rejected :
    (checkNativeGenericGlobalBuffer (withWindows [secondThreadWindow]) geometry input).isOk=false := by
  decide

/-- The first byte is ordinary global;later bytes cross a shared window. -/
theorem crossing_window_rejected :
    (checkNativeGenericGlobalBuffer (withWindows [crossedWindow]) geometry input).isOk=false := by
  decide

theorem constant_window_rejected :
    (checkNativeGenericGlobalBuffer (withWindows [constantWindow]) geometry input).isOk=false := by
  decide

/-- Entry-parameter aliases reside inside global;checking only resolve's
space would accept them and confuse device input with immutable host input. -/
theorem immutable_parameter_alias_rejected :
    (checkNativeGenericGlobalBuffer (withWindows [parameterWindow]) geometry input).isOk=false := by
  decide

theorem contradictory_windows_rejected :
    (checkNativeGenericGlobalBuffer
      (withWindows [constantWindow,⟨.device 0,.generic,4096,8,by decide,by decide,.shared owner⟩])
      geometry input).isOk=false := by
  decide

theorem generic_width_overflow_rejected :
    (checkNativeGenericGlobalBuffer
      {NativeMemory.environment with addressing:={NativeMemory.environment.addressing with
        widths:={NativeMemory.environment.addressing.widths with genericWidth:=.b32}}}
      geometry ⟨0xffffffff,[1,2],[]⟩).isOk=false := by
  decide

/-- Classification alone does not invent allocation;the same original
global initializer subsequently rejects an unmapped supplied byte. -/
theorem unallocated_global_still_rejected :
    (initializeNativeGenericGlobalInputs
      {NativeMemory.environment with layout:=fun _=>none}
      geometry (fun _=>.bits 0) [⟨4096,[1],[]⟩]).isOk=false := by
  cbv

#print axioms actual_generic_buffer_classified
#print axioms actual_generic_bytes_initialize_original_image
#print axioms second_thread_shadow_rejected
#print axioms crossing_window_rejected
#print axioms immutable_parameter_alias_rejected
#print axioms generic_width_overflow_rejected
#print axioms unallocated_global_still_rejected
end
end PTX.Model.Tests.NativeGenericMemory
