import Frontend.NativeGenericMemory
import Frontend.NativeLaunch

namespace PTX.Model.Source

/-- Optional generic-pointer device-buffer entry. Checks every launch
thread's actual window metadata before reusing the SAME source launcher.
No alternate step/Oracle/Consistent or assumed output is introduced. -/
noncomputable def decodeNativeGenericInputSourceLaunch
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (base : InitialMemory) (parameters : List (BitVec 8))
    (buffers : List NativeGenericGlobalBuffer) (fields : List NativeParameterFloatField := []) :
    M KernelLaunch := do
  let checked←buffers.mapM (checkNativeGenericGlobalBuffer memory geometry)
  decodeNativeInputSourceLaunch sourceModule symbols model geometry profile memory base parameters checked fields

theorem decodeNativeGenericInputSourceLaunch_of_checks
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (base : InitialMemory) (parameters : List (BitVec 8))
    (buffers : List NativeGenericGlobalBuffer) (checked : List NativeGlobalBuffer)
    (kernel : KernelLaunch) {fields : List NativeParameterFloatField}
    (classified : buffers.mapM (checkNativeGenericGlobalBuffer memory geometry)=.ok checked)
    (launched : decodeNativeInputSourceLaunch sourceModule symbols model geometry profile
      memory base parameters checked fields=.ok kernel) :
    decodeNativeGenericInputSourceLaunch sourceModule symbols model geometry profile
      memory base parameters buffers fields=.ok kernel := by
  simpa only [decodeNativeGenericInputSourceLaunch,classified,bind,Except.bind] using launched

theorem decodeNativeGenericInputSourceLaunch_sound
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (base : InitialMemory) (parameters : List (BitVec 8))
    (buffers : List NativeGenericGlobalBuffer) (kernel : KernelLaunch)
    {fields : List NativeParameterFloatField}
    (success : decodeNativeGenericInputSourceLaunch sourceModule symbols model geometry profile
      memory base parameters buffers fields=.ok kernel) :
    ∃ checked,buffers.mapM (checkNativeGenericGlobalBuffer memory geometry)=.ok checked ∧
      decodeNativeInputSourceLaunch sourceModule symbols model geometry profile
        memory base parameters checked fields=.ok kernel := by
  unfold decodeNativeGenericInputSourceLaunch at success
  cases classified : buffers.mapM (checkNativeGenericGlobalBuffer memory geometry) with
  | error reason=>simp [classified,bind,Except.bind] at success
  | ok checked=>exact ⟨checked,rfl,by simpa only [classified,bind,Except.bind] using success⟩

#print axioms decodeNativeGenericInputSourceLaunch_of_checks
#print axioms decodeNativeGenericInputSourceLaunch_sound
end PTX.Model.Source
