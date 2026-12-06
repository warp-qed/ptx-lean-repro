import Kernels.HopperMatmulParam.InputByteLayoutProof
import Kernels.HopperMatmulParam.ParameterWindowProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem generic_address_resolves (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (raw : BitVec 64) :
    (memory p initial).addressing.resolve ((geometry p).threadId thread) .generic raw=
      some ⟨.global p.launch.device,raw⟩:=by
  simp [memory,AddressModel.resolve,AddressWidths.forSpace,AddressModel.truncate64_eq,
    AddressModel.matchingWindows,pre.parameterTarget,AddressWindow.shadowsGlobal,
    AddressModel.directTarget,geometry,LaunchGeometry.threadId]

/-- Every byte of the descriptor read is the actual immutable ABI object.
The event still has its generic/global address and full 128-byte footprint. -/
theorem descriptor_access_byte_layout (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2) (map : TensorMap2D)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
      ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access)
    (i : Fin access.footprint.size) :
    (memory p initial).layout (access.footprint.byteAt i)=some ⟨3,128*role.val+i.val⟩:=by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,payloadEq,positive,rawAligned,aligned,matching,allocated⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread) .generic _ _ 64 access made
  have index : i.val<128:=by simpa only [sizeEq] using i.isLt
  have actual:=matching i
  rw [generic_address_resolves p initial a b pre thread] at actual
  have byteEq:= (Option.some.inj actual).symm
  have sum : (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))+BitVec.ofNat 64 i.val=
      p.parameterWindow.base+BitVec.ofNat 64 (128*role.val+i.val):=by
    rw [BitVec.ofNat_add,BitVec.add_assoc]
  rw [sum] at byteEq
  rw [byteEq]
  exact pre_buffer_byte_layout p initial a b pre .arguments (128*role.val+i.val)
    (by have cap:=pre.parameterCapacity;have bound:=role.isLt;change 128*role.val+i.val<p.parameterWindow.size;omega)

#print axioms generic_address_resolves
#print axioms descriptor_access_byte_layout
end HopperMatmulParam
