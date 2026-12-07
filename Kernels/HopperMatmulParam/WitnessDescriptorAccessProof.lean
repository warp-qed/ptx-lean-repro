import Kernels.HopperMatmulParam.WitnessTmaElementsProof
import Kernels.HopperMatmulParam.FixedTransferInputProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The descriptor access uses its real generic alias of the immutable
launch object. No descriptor value is requested from the Oracle. -/
theorem descriptor_access_exists (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2) (map : TensorMap2D) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
        (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
        ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access ∧
      access.footprint.space=.global p.launch.device := by
  let offset:=128*role.val
  let raw:=p.parameterWindow.base+BitVec.ofNat 64 offset
  have capacity:=pre.parameterCapacity
  have roleBound:=role.isLt
  have inside : offset+128 ≤ p.parameterWindow.size := by dsimp only [offset];omega
  have noWrap:=pre.noWrap .arguments
  change p.parameterWindow.base.toNat+p.parameterWindow.size≤2^64 at noWrap
  have rawNat : raw.toNat=p.parameterWindow.base.toNat+offset :=
    pre_buffer_byte_pointer_nat p initial a b pre .arguments offset (by change offset<p.parameterWindow.size;omega)
  have bounded : raw.toNat+128 ≤ 2^64 := by omega
  have baseAligned:=pre.aligned .arguments
  change p.parameterWindow.base.toNat%64=0 at baseAligned
  have aligned : raw.toNat%64=0 := by rw [rawNat,Nat.add_mod,baseAligned];dsimp only [offset];omega
  let footprint : Footprint:=⟨.global p.launch.device,raw,128,by decide,bounded⟩
  let access : MemoryAccess SymbolicByte:=⟨footprint,fun i=>.tensorMapFragment map i⟩
  refine ⟨access,?_,rfl⟩
  apply MachineState.makeMemoryAccess_of_valid
    (hinput:=descriptor_input_span p initial a b pre thread role)
    (memory p initial) ((geometry p).threadId thread) .generic raw
      ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64 ⟨.global p.launch.device,raw⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressModel.matchingWindows,AddressWindow.shadowsGlobal,
      AddressWidths.forSpace,AddressModel.truncate64_eq,pre.parameterSource,pre.parameterTarget,
      geometry,LaunchGeometry.threadId]
  · decide
  · exact aligned
  · exact aligned
  · intro i
    have addition : raw+BitVec.ofNat 64 i.val=BitVec.ofNat 64 (raw.toNat+i.val) := by
      rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressModel.matchingWindows,AddressWindow.shadowsGlobal,AddressWidths.forSpace,AddressModel.truncate64_eq,
      pre.parameterSource,pre.parameterTarget,geometry,LaunchGeometry.threadId,Footprint.byteAt,addition]
  · intro i
    have allocated:=pre_buffer_byte_layout_nat p initial a b pre .arguments (offset+i.val) (by
      change offset+i.val<p.parameterWindow.size
      have bound : i.val<128:=i.isLt
      omega)
    have actualAddress : footprint.byteAt i=
        ⟨.global p.launch.device,BitVec.ofNat 64 (p.parameterWindow.base.toNat+(offset+i.val))⟩ := by
      simp only [Footprint.byteAt,footprint,rawNat,Nat.add_assoc]
    simp only [Params.pointer,Buffer.allocation] at allocated
    rw [actualAddress,allocated]
    rfl

theorem actual_descriptor_read (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState)
    (spec : Tma2DInstruction) (role : Fin 2) (map : TensorMap2D)
    (pointer : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))) :
    ∃ event : Event SymbolicByte,
      state.tensorMapRead (geometry p) thread (memory p initial) spec map=.ok event := by
  obtain ⟨access,made,space⟩:=descriptor_access_exists p initial a b pre thread role map
  refine ⟨⟨.asynchronous ((geometry p).threadId thread) state.instruction 1 0,
    .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.tensormap⟩,some access,none⟩⟩,?_⟩
  simp [MachineState.tensorMapRead,pointer,made,space,bind,pure,Except.bind,Except.pure]

#print axioms descriptor_access_exists
#print axioms actual_descriptor_read
end HopperMatmulParam.Witness
