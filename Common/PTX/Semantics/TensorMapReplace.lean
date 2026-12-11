import Common.PTX.Base.FixedTensorMapInput

namespace PTX.Model

/-- The connected field is .tile.global_address.b1024.b64. Other fields
require their own represented metadata and must not lower through this form.
The source decoder, target checks and unified admission are separate layers. -/
structure TensorMapReplaceInstruction where
  space : AddressSpace
  address : MemoryOperand
  newBase : Operand

/-- Natural alignment follows §6.4.1 and the whole128B access specified by
§9.7.10.29. TMA's separate64B descriptor-read rule is not reused for updates. -/
def tensorMapObjectBytes (map : TensorMap2D) : EncodedScalar :=
  ⟨128,by decide,SymbolicByte.tensorMapFragment map⟩

def tensorMapReplaceSpace : AddressSpace → Bool
  | .generic | .global | .sharedCTA => true
  | _ => false

def tensorMapReplaceDestination (thread : ThreadId) : MemorySpace → Bool
  | .global device => device == thread.cta.cluster.device
  | .shared owner => owner == thread.cta
  | _ => false

namespace MachineState

/-- A successful field update retains both whole-object data facets.
This is neither an undocumented physical byte encoder nor an atomic event. -/
structure TensorMapReplaceData where
  raw : BitVec 64
  old : TensorMap2D
  newBase : BitVec 64
  read : MemoryAccess SymbolicByte
  write : MemoryAccess SymbolicByte

def TensorMapReplaceData.updated (data : TensorMapReplaceData) : TensorMap2D :=
  { data.old with base := data.newBase }

def TensorMapReplaceData.operation (data : TensorMapReplaceData) (thread : ThreadId) :
    MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread,.tensorMapReplace,⟨.weak,none,.generic⟩,some data.read,some data.write⟩

/-- Only mutable global or own-CTA shared storage can be updated. The old
opaque object is a candidate Oracle read, later constrained by the SAME
public memory graph. The replacement pointer is an actual64-bit operand.
No map.valid guard is added: field replacement can temporarily produce a
map unsuitable for a later TMA; that consumer keeps its own validity checks. -/
noncomputable def prepareTensorMapReplace (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction) : Except MachineFault TensorMapReplaceData := by
  classical
  exact do
    if !tensorMapReplaceSpace spec.space then
      throw (.memory "tensormap.replace requires generic, global or shared::cta")
    let raw ← s.memoryPointer geometry thread spec.address
    let newBase ← bits 64 (← s.operand geometry thread spec.newBase)
    let old ← readTensorMap2D oracle s.query
    let read ← makeMemoryAccess environment (geometry.threadId thread) spec.space raw
      (tensorMapObjectBytes old)
    if !tensorMapReplaceDestination (geometry.threadId thread) read.footprint.space then
      throw (.memory "tensormap.replace destination must be global or own CTA shared storage")
    checkEntryParameterWrite environment (geometry.threadId thread) read.footprint
    let write ← makeMemoryAccess environment (geometry.threadId thread) spec.space raw
      (tensorMapObjectBytes {old with base:=newBase})
    let data : TensorMapReplaceData := ⟨raw,old,newBase,read,write⟩
    if (data.operation (geometry.threadId thread)).wellFormed then
      return data
    else throw (.memory "malformed whole-object tensor-map replacement")

/-- One weak generic-proxy whole-object update; no RMW atomicity or implicit
proxy publication is inferred. The immutable entry-parameter reader is
unchanged. A failure emits no event and consumes no committed query. -/
noncomputable def evalTensorMapReplace (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : TensorMapReplaceInstruction) : Except MachineFault MachineState := do
  let data ← s.prepareTensorMapReplace geometry thread environment oracle spec
  return { (s.emitMemory geometry thread (data.operation (geometry.threadId thread))).advance
    with query:=s.query+1 }

end MachineState
end PTX.Model
