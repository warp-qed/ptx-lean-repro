import Kernels.HopperMatmulParam.WitnessScalarParameterValueProof
import Kernels.HopperMatmulParam.WitnessAccessProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Value preservation through the real checked global access constructor.
The payload premise describes one chosen transfer; it is not a Pre/Oracle
restriction for universal kernel correctness. -/
theorem global_input_access_initial_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (offset : Nat)
    (payload : EncodedScalar) (inside : offset+payload.size ≤ p.byteLength buffer)
    (bytes : ∀ i,payload.bytes i=initial ⟨buffer.allocation,offset+i.val⟩)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (p.pointer buffer+BitVec.ofNat 64 offset) payload payload.size=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value) :
    byte.allocation=buffer.allocation ∧ initial byte=value := by
  obtain ⟨address,resolved,space,base,width,values,rest⟩ :=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread)
      .global (p.pointer buffer+BitVec.ofNat 64 offset) payload payload.size access made
  have addressEq : address=⟨.global p.launch.device,p.pointer buffer+BitVec.ofNat 64 offset⟩ := by
    simpa [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      AddressModel.truncate64_eq,geometry,LaunchGeometry.threadId] using resolved.symm
  rw [addressEq] at space base
  obtain ⟨index,layout,readValue⟩ := (access.atPhysical_iff_index _ byte value).mp physical
  have positive := payload.positive
  have payloadIndex : index.val < payload.size := by rw [←width];exact index.isLt
  have rawNat := pre_buffer_byte_pointer_nat p initial a b pre buffer offset (by omega)
  have known := pre_buffer_byte_layout_nat p initial a b pre buffer (offset+index.val) (by omega)
  have byteAddress : access.footprint.byteAt index =
      ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+(offset+index.val))⟩ := by
    simp only [Footprint.byteAt,space,base,rawNat,Nat.add_assoc]
  rw [byteAddress] at layout
  have byteEq : byte=⟨buffer.allocation,offset+index.val⟩ :=
    Option.some.inj (layout.symm.trans known)
  refine ⟨congrArg PhysicalByte.allocation byteEq,?_⟩
  rw [byteEq]
  have fromPayload := access.payload_apply_of_heq payload.bytes width values index
  exact (bytes (index.cast width)).symm.trans (fromPayload.symm.trans readValue)

theorem matrix_global_input_read_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (input : buffer=.a ∨ buffer=.b) (offset : Nat)
    (payload : EncodedScalar) (inside : offset+payload.size ≤ p.byteLength buffer)
    (bytes : ∀ i,payload.bytes i=initial ⟨buffer.allocation,offset+i.val⟩)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (p.pointer buffer+BitVec.ofNat 64 offset) payload payload.size=.ok access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (read : Nat) (source : WriteSource)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  have facts := global_input_access_initial_facts p initial a b pre thread buffer offset payload inside bytes access made byte value physical
  have noOutput : byte.allocation≠2 := by
    rcases input with rfl | rfl
    all_goals
      have allocation := facts.1
      simp only [Buffer.allocation] at allocation
      omega
  have noShared : byte.allocation≠6 := by
    rcases input with rfl | rfl
    all_goals
      have allocation := facts.1
      simp only [Buffer.allocation] at allocation
      omega
  have absent := input_unwritten_of_original_pre p profile initial a b pre
    (matrixObserved p profile initial a b pre) (kernel_admitted p profile initial)
    (matrix_observed_complete p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre)
    byte noOutput noShared
  have sourceEq := matrix_memory_initial_source_of_no_writers p profile initial a b pre byte read source absent readsFrom
  rw [sourceEq]
  exact facts.2

#print axioms global_input_access_initial_facts
#print axioms matrix_global_input_read_value
end HopperMatmulParam.Witness
