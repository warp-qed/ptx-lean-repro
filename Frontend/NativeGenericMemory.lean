import Frontend.NativeMemoryRules

namespace PTX.Model.Source

/-- Host-supplied GENERIC device pointer and bytes. It is a distinct input
type from a state-space global address;format fields carry no data values. -/
structure NativeGenericGlobalBuffer where
  address : BitVec 64
  bytes : List (BitVec 8)
  fields : List NativeGlobalFloatField := []

def NativeGenericGlobalBuffer.toGlobalBuffer (buffer : NativeGenericGlobalBuffer) : NativeGlobalBuffer :=
  ⟨buffer.address,buffer.bytes,buffer.fields⟩

/-- PTX9.4 §6.4.1.1:generic global pointers preserve their numeric address,
unless a const/local/shared window shadows global. Parameter aliases within
global must remain immutable host input and are rejected here too.
Check ALL launch threads,including thread-owned windows,and ALL bytes. -/
def NativeGenericGlobalBuffer.globalForLaunch (buffer : NativeGenericGlobalBuffer)
    (memory : MemoryEnvironment) (geometry : LaunchGeometry) : Bool :=
  geometry.threads.all fun thread =>
    (List.range buffer.bytes.length).all fun index =>
      decide (memory.addressing.resolve thread .generic
        (buffer.address+BitVec.ofNat 64 index)=
          some ⟨.global geometry.launch.device,buffer.address+BitVec.ofNat 64 index⟩) &&
      decide (memory.addressing.entryParameterAddress thread .generic
        (buffer.address+BitVec.ofNat 64 index)=.ok none)

/-- No truncation or window crossing is silently repaired. After successful
classification,the ORIGINAL global-buffer adapter checks allocation/global
width,normalizes actual finite floats and rejects physical duplicates. -/
def checkNativeGenericGlobalBuffer (memory : MemoryEnvironment) (geometry : LaunchGeometry)
    (buffer : NativeGenericGlobalBuffer) : M NativeGlobalBuffer :=
  if buffer.address.toNat+buffer.bytes.length≤
      2^(memory.addressing.widths.forSpace .generic).bits then
    if buffer.globalForLaunch memory geometry then .ok buffer.toGlobalBuffer
    else .error "native generic input is not ordinary global storage for every launch thread and byte"
  else .error "native generic input exceeds its address width"


noncomputable def initializeNativeGenericGlobalInputs
    (memory : MemoryEnvironment) (geometry : LaunchGeometry) (base : InitialMemory)
    (buffers : List NativeGenericGlobalBuffer) : M InitialMemory := do
  let checked←buffers.mapM (checkNativeGenericGlobalBuffer memory geometry)
  initializeNativeGlobalInputs memory geometry.launch.device base checked

theorem native_generic_global_buffer_of_checks (memory : MemoryEnvironment)
    (geometry : LaunchGeometry) (buffer : NativeGenericGlobalBuffer)
    (bound : buffer.address.toNat+buffer.bytes.length≤
      2^(memory.addressing.widths.forSpace .generic).bits)
    (global : buffer.globalForLaunch memory geometry=true) :
    checkNativeGenericGlobalBuffer memory geometry buffer=.ok buffer.toGlobalBuffer := by
  simp [checkNativeGenericGlobalBuffer,bound,global]


theorem native_generic_global_buffer_sound (memory : MemoryEnvironment)
    (geometry : LaunchGeometry) (buffer : NativeGenericGlobalBuffer) (checked : NativeGlobalBuffer)
    (success : checkNativeGenericGlobalBuffer memory geometry buffer=.ok checked) :
    buffer.address.toNat+buffer.bytes.length≤
      2^(memory.addressing.widths.forSpace .generic).bits ∧
    buffer.globalForLaunch memory geometry=true ∧ checked=buffer.toGlobalBuffer := by
  by_cases bound : buffer.address.toNat+buffer.bytes.length≤
      2^(memory.addressing.widths.forSpace .generic).bits
  · by_cases ordinary : buffer.globalForLaunch memory geometry=true
    · have same : buffer.toGlobalBuffer=checked := by
        simpa [checkNativeGenericGlobalBuffer,bound,ordinary] using success
      exact ⟨bound,ordinary,same.symm⟩
    · have no : buffer.globalForLaunch memory geometry=false := Bool.eq_false_iff.mpr ordinary
      simp [checkNativeGenericGlobalBuffer,bound,no] at success
  · simp [checkNativeGenericGlobalBuffer,bound] at success


/-- This guarantee comes from the accepted input itself,no extra Kernel Pre.
The immutable-parameter test uses the SAME lookup as actual ld.param aliases. -/
theorem native_generic_global_buffer_every_thread_byte (memory : MemoryEnvironment)
    (geometry : LaunchGeometry) (buffer : NativeGenericGlobalBuffer) (checked : NativeGlobalBuffer)
    (success : checkNativeGenericGlobalBuffer memory geometry buffer=.ok checked)
    (thread : ThreadCoord geometry) (index : Fin buffer.bytes.length) :
    memory.addressing.resolve (geometry.threadId thread) .generic
      (buffer.address+BitVec.ofNat 64 index.val)=
        some ⟨.global geometry.launch.device,buffer.address+BitVec.ofNat 64 index.val⟩ ∧
    memory.addressing.entryParameterAddress (geometry.threadId thread) .generic
      (buffer.address+BitVec.ofNat 64 index.val)=.ok none := by
  have checkedAll := (native_generic_global_buffer_sound memory geometry buffer checked success).2.1
  simp only [NativeGenericGlobalBuffer.globalForLaunch,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq] at checkedAll
  exact checkedAll (geometry.threadId thread) (geometry.threadId_mem thread)
    index.val (List.mem_range.mpr index.isLt)

theorem initializeNativeGenericGlobalInputs_of_checks
    (memory : MemoryEnvironment) (geometry : LaunchGeometry) (base initial : InitialMemory)
    (buffers : List NativeGenericGlobalBuffer) (checked : List NativeGlobalBuffer)
    (classified : buffers.mapM (checkNativeGenericGlobalBuffer memory geometry)=.ok checked)
    (initialized : initializeNativeGlobalInputs memory geometry.launch.device base checked=.ok initial) :
    initializeNativeGenericGlobalInputs memory geometry base buffers=.ok initial := by
  simpa only [initializeNativeGenericGlobalInputs,classified,bind,Except.bind] using initialized

theorem initializeNativeGenericGlobalInputs_sound
    (memory : MemoryEnvironment) (geometry : LaunchGeometry) (base initial : InitialMemory)
    (buffers : List NativeGenericGlobalBuffer)
    (success : initializeNativeGenericGlobalInputs memory geometry base buffers=.ok initial) :
    ∃ checked,buffers.mapM (checkNativeGenericGlobalBuffer memory geometry)=.ok checked ∧
      initializeNativeGlobalInputs memory geometry.launch.device base checked=.ok initial := by
  unfold initializeNativeGenericGlobalInputs at success
  cases classified : buffers.mapM (checkNativeGenericGlobalBuffer memory geometry) with
  | error reason=>simp [classified,bind,Except.bind] at success
  | ok checked=>exact ⟨checked,rfl,by simpa only [classified,bind,Except.bind] using success⟩

#print axioms native_generic_global_buffer_sound
#print axioms native_generic_global_buffer_every_thread_byte
#print axioms initializeNativeGenericGlobalInputs_sound
end PTX.Model.Source
