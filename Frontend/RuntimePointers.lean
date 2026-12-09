import Frontend.Module
import Common.PTX.Base.ParameterImageRules

namespace PTX.Model.Source

/-- Storage remains the host argument's declared integer/bit width; the
address is read from the immutable launch image, never from an Oracle. -/
def sourcePointerStorageWidth (declaration : ParameterDecl) : M IntegerWidth := do
  let width←match declaration.typeToken with
    | ".u32" | ".s32" | ".b32"=>pure IntegerWidth.w32
    | ".u64" | ".s64" | ".b64"=>pure IntegerWidth.w64
    | _=>throw "pointer parameter storage requires a connected 32/64-bit integer or bit type"
  unless declaration.width=width.bits ∧ declaration.count=1 ∧ !declaration.isArray do
    throw "pointer parameter storage metadata disagrees with its declared type"
  pure width

def sourceParameterSlotAddress (geometry : LaunchGeometry) (slot : ParameterSlot) : ByteAddress :=
  ⟨.kernelParam geometry.launch.device geometry.launch.grid,BitVec.ofNat 64 slot.offset⟩

noncomputable def readSourcePointerSlot (geometry : LaunchGeometry)
    (memory : MemoryEnvironment) (slot : ParameterSlot) : M (BitVec 64) := do
  let width←sourcePointerStorageWidth slot.declaration
  let some (value,_) := EntryParameters.readValue memory.entryParameters
    (sourceParameterSlotAddress geometry slot) (.unsigned width)
    | throw "missing or malformed immutable pointer parameter"
  match value with
  | .bits actual bits=>
      unless actual=width.bits do throw "decoded pointer parameter has unexpected width"
      pure (bits.setWidth 64)
  | _=>throw "pointer parameter did not decode to an integer address"

/-- A generic pointer attribute ranges over the four documented pointee
spaces. Explicit attributes use their state-specific addresses. Ownership
is checked for the actual launched thread, not a chosen representative. -/
def sourcePointerSpaceCompatible (pointerInfo : Option AddressSpace) (thread : ThreadId)
    (space : MemorySpace) : Bool :=
  match pointerInfo,space with
  | some .global,.global device | some .constant,.constant device=>
      device==thread.cta.cluster.device
  | some .local,.local owner=>owner==thread
  | some .sharedCTA,.shared owner=>owner==thread.cta
  | none,.global device | none,.constant device=>device==thread.cta.cluster.device
  | none,.local owner=>owner==thread
  | none,.shared owner=>owner.cluster==thread.cta.cluster
  | _,_=>false

noncomputable def validateSourcePointerSlot (geometry : LaunchGeometry)
    (memory : MemoryEnvironment) (slot : ParameterSlot) : M Unit := do
  match slot.declaration.pointer with
  | none=>pure ()
  | some pointerInfo=>
      unless 0<pointerInfo.alignment ∧
          pointerInfo.alignment &&& (pointerInfo.alignment-1)=0 do
        throw "pointer pointee alignment must be a nonzero power of two"
      let raw←readSourcePointerSlot geometry memory slot
      unless raw.toNat%pointerInfo.alignment=0 do
        throw "pointer parameter value violates pointee alignment"
      geometry.threads.forM fun thread=>do
        let some address:=memory.addressing.resolve thread (pointerInfo.space.getD .generic) raw
          | throw "pointer parameter has an ambiguous or unresolved address"
        unless sourcePointerSpaceCompatible pointerInfo.space thread address.space do
          throw "pointer parameter resolves outside its declared pointee space"
        unless address.offset.toNat%pointerInfo.alignment=0 do
          throw "resolved pointer parameter violates pointee alignment"

/-- Validate actual runtime pointer metadata at its source ABI slot. No
allocation/dereference requirement is added: a null or unused unallocated
pointer is not rejected merely because no object is read by this check. -/
noncomputable def validateSourcePointerAttributes (layout : ParameterLayout)
    (geometry : LaunchGeometry) (memory : MemoryEnvironment) : M Unit :=
  layout.slots.forM (validateSourcePointerSlot geometry memory)

end PTX.Model.Source
