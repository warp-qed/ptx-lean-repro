import Kernels.HopperMatmulParam.WitnessDescriptorAccessProof
import Kernels.HopperMatmulParam.WitnessMemoryReadSourceIntervalProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
theorem descriptor_access_shape (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2) (map : TensorMap2D) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
        (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
        ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access ∧
      access.footprint.space=.global p.launch.device ∧
      access.footprint.base=p.parameterWindow.base+BitVec.ofNat 64 (128*role.val) ∧
      ∃ width : access.footprint.size=128,
        ∀ i,access.payload i=SymbolicByte.tensorMapFragment map (i.cast width) := by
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
  refine ⟨access,?_,rfl,rfl,rfl,by intro i;rfl⟩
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


theorem descriptor_access_initial_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
      ⟨128,by decide,fun i=>.tensorMapFragment (inputMap p role) i⟩ 64=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    byte.allocation=3 ∧ initial byte=value := by
  obtain ⟨actual,actualMade,space,base,width,values⟩ :=
    descriptor_access_shape p initial a b pre thread role (inputMap p role)
  have same := Except.ok.inj (made.symm.trans actualMade)
  subst actual
  obtain ⟨index,layout,readValue⟩ := (access.atPhysical_iff_index _ byte value).mp physical
  have capacity := pre.parameterCapacity
  have roleBound := role.isLt
  have indexBound : index.val < 128 := by rw [←width];exact index.isLt
  have rawNat := pre_buffer_byte_pointer_nat p initial a b pre .arguments (128*role.val) (by change 128*role.val < p.parameterWindow.size;omega)
  have known := pre_buffer_byte_layout_nat p initial a b pre .arguments (128*role.val+index.val) (by change 128*role.val+index.val < p.parameterWindow.size;omega)
  change (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)).toNat =
    p.parameterWindow.base.toNat+128*role.val at rawNat
  simp only [Params.pointer,Buffer.allocation] at known
  have address : access.footprint.byteAt index =
      ⟨.global p.launch.device,BitVec.ofNat 64 (p.parameterWindow.base.toNat+(128*role.val+index.val))⟩ := by
    simp only [Footprint.byteAt,space,base,rawNat,Nat.add_assoc]
  have byteEq : byte=⟨3,128*role.val+index.val⟩ := by
    rw [address] at layout
    exact Option.some.inj (layout.symm.trans known)
  refine ⟨congrArg PhysicalByte.allocation byteEq,?_⟩
  rw [byteEq]
  rw [pre.parameters ⟨128*role.val+index.val,by omega⟩]
  rw [←readValue,values index]
  have upper : 128+index.val < 256 := by omega
  fin_cases role <;> simp [parameterByte,inputMap,indexBound,upper,Fin.ext_iff]

theorem matrix_descriptor_read_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
      ⟨128,by decide,fun i=>.tensorMapFragment (inputMap p role) i⟩ 64=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (read : Nat) (source : WriteSource)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  have facts := descriptor_access_initial_facts p initial a b pre thread role access made byte value physical
  have absent := input_unwritten_of_original_pre p profile initial a b pre
    (matrixObserved p profile initial a b pre) (kernel_admitted p profile initial)
    (matrix_observed_complete p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre)
    byte (by omega) (by omega)
  have sourceEq := matrix_memory_initial_source_of_no_writers p profile initial a b pre byte read source absent readsFrom
  rw [sourceEq]
  exact facts.2

#print axioms descriptor_access_initial_facts
#print axioms matrix_descriptor_read_value

end HopperMatmulParam.Witness
