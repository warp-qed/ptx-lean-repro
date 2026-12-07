import Frontend.NativeMemory

namespace PTX.Model.Source

/-- One input adapter combines actual host parameter bytes and actual device
input-buffer bytes, then calls the SAME source launch and interpreter.
Field/relocation metadata remains explicit ABI input; no expected output,
Oracle answer, alternate Consistent or arithmetic semantics is an argument. -/
noncomputable def decodeNativeInputSourceLaunch
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (base : InitialMemory) (parameters : List (BitVec 8))
    (buffers : List NativeGlobalBuffer) (fields : List NativeParameterFloatField := []) :
    M KernelLaunch := do
  let initial←initializeNativeGlobalInputs memory geometry.launch.device base buffers
  decodeNativeParameterSourceLaunch sourceModule symbols model geometry profile
    memory initial parameters fields

theorem decodeNativeInputSourceLaunch_of_checks
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (base initial : InitialMemory) (parameters : List (BitVec 8))
    (buffers : List NativeGlobalBuffer) (kernel : KernelLaunch)
    {fields : List NativeParameterFloatField}
    (initialized : initializeNativeGlobalInputs memory geometry.launch.device base buffers=.ok initial)
    (launched : decodeNativeParameterSourceLaunch sourceModule symbols model geometry profile
      memory initial parameters fields=.ok kernel) :
    decodeNativeInputSourceLaunch sourceModule symbols model geometry profile
      memory base parameters buffers fields=.ok kernel := by
  simpa only [decodeNativeInputSourceLaunch,initialized,bind,Except.bind] using launched

/-- A successful combined entry cannot bypass checked initialization or the
existing source launch. This is an adapter provenance theorem, not a driver
ABI theorem or a new Kernel correctness certificate. -/
theorem decodeNativeInputSourceLaunch_sound
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (base : InitialMemory) (parameters : List (BitVec 8))
    (buffers : List NativeGlobalBuffer) (kernel : KernelLaunch)
    {fields : List NativeParameterFloatField}
    (success : decodeNativeInputSourceLaunch sourceModule symbols model geometry profile
      memory base parameters buffers fields=.ok kernel) :
    ∃ initial,initializeNativeGlobalInputs memory geometry.launch.device base buffers=.ok initial ∧
      decodeNativeParameterSourceLaunch sourceModule symbols model geometry profile
        memory initial parameters fields=.ok kernel := by
  unfold decodeNativeInputSourceLaunch at success
  cases checked : initializeNativeGlobalInputs memory geometry.launch.device base buffers with
  | error reason=>simp [checked,bind,Except.bind] at success
  | ok initial=>
    exact ⟨initial,rfl,by simpa only [checked,bind,Except.bind] using success⟩

#print axioms decodeNativeInputSourceLaunch_of_checks
#print axioms decodeNativeInputSourceLaunch_sound
end PTX.Model.Source
