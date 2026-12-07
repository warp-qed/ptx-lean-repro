import Kernels.HopperMatmulParam.WitnessDescriptorInitialValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem scalar_parameter_access_initial_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slot : ScalarParameter) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (scalarParameterAccess p slot).atPhysical (memory p initial).layout byte value) :
    byte.allocation=3 ∧ initial byte=value := by
  obtain ⟨index,layout,payload⟩ := ((scalarParameterAccess p slot).atPhysical_iff_index _ byte value).mp physical
  have cap := pre.parameterCapacity
  have indexBound := index.isLt
  have within : slot.offset+index.val < p.parameterWindow.size := by
    cases slot <;>
      simp only [scalarParameterAccess,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,
        encodeInteger,IntegerWidth.bytes,IntegerWidth.bits] at indexBound
    all_goals simp only [ScalarParameter.offset];omega
  have small : slot.offset+index.val < 2^64 := by
    have range := p.parameterWindow.noWrap
    omega
  have baseSmall : slot.offset < 2^64 := by cases slot <;> decide
  have baseNat : (BitVec.ofNat 64 slot.offset).toNat=slot.offset := Nat.mod_eq_of_lt baseSmall
  have reduced : (slot.offset+index.val)%18446744073709551616=slot.offset+index.val :=
    Nat.mod_eq_of_lt small
  have known : (memory p initial).layout ((scalarParameterAccess p slot).footprint.byteAt index) =
      some ⟨3,slot.offset+index.val⟩ := by
    simp [memory,scalarParameterAccess,Footprint.byteAt,baseNat,reduced,within,small]
  have byteEq : byte=⟨3,slot.offset+index.val⟩ := Option.some.inj (layout.symm.trans known)
  refine ⟨congrArg PhysicalByte.allocation byteEq,?_⟩
  rw [byteEq]
  have abiBound : slot.offset+index.val < 268 := by
    cases slot <;>
      simp only [scalarParameterAccess,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,
        encodeInteger,IntegerWidth.bytes,IntegerWidth.bits] at indexBound
    all_goals simp only [ScalarParameter.offset];omega
  rw [pre.parameters ⟨slot.offset+index.val,abiBound⟩]
  rw [←payload]
  cases slot with
  | output =>
    change Fin 8 at index
    have low : ¬256+index.val < 128 := by omega
    have middle : ¬256+index.val < 256 := by omega
    have upper : 256+index.val < 264 := by have bound:=index.isLt;omega
    simp [parameterByte,scalarParameterAccess,ScalarParameter.offset,scalarParameterPayload,
      ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits,BitVec.cast_eq,low,middle,upper,Fin.ext_iff] <;> rfl
  | slices =>
    change Fin 4 at index
    have low : ¬264+index.val < 128 := by omega
    have middle : ¬264+index.val < 256 := by omega
    have upper : ¬264+index.val < 264 := by omega
    simp [parameterByte,scalarParameterAccess,ScalarParameter.offset,scalarParameterPayload,
      ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits,BitVec.cast_eq,low,middle,upper,Fin.ext_iff] <;> rfl

theorem matrix_scalar_parameter_read_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slot : ScalarParameter) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (scalarParameterAccess p slot).atPhysical (memory p initial).layout byte value)
    (read : Nat) (source : WriteSource)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  have facts := scalar_parameter_access_initial_facts p initial a b pre slot byte value physical
  have absent := input_unwritten_of_original_pre p profile initial a b pre
    (matrixObserved p profile initial a b pre) (kernel_admitted p profile initial)
    (matrix_observed_complete p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre)
    byte (by omega) (by omega)
  have sourceEq := matrix_memory_initial_source_of_no_writers p profile initial a b pre byte read source absent readsFrom
  rw [sourceEq]
  exact facts.2

#print axioms scalar_parameter_access_initial_facts
#print axioms matrix_scalar_parameter_read_value
end HopperMatmulParam.Witness
