import Kernels.HopperMatmulParam.WitnessOutputValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_tagged_output_byte_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (byte : Fin 2048) (value : SymbolicByte)
    (tag : TaggedOutputWrite p profile initial (matrixObserved p profile initial a b pre) w id ⟨2,byte.val⟩ value) :
    value=matrixByte .f32 false 64 8 (product p a b) byte := by
  have valueEq := matrix_raw_output_value p profile initial a b pre tag.thread tag.snapshot tag.element
  have position:=congrArg PhysicalByte.offset tag.position
  change byte.val=4*((wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).row.val*8+
    (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).column.val)+tag.index.val at position
  rw [tag.payload,valueEq]
  exact (matrix_byte_row_major (product p a b) byte _ _ (tag.index.cast tag.size) position).symm

theorem matrix_memory_output_value
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (read : Nat) (byte : PhysicalByte) (source : WriteSource) (value : SymbolicByte)
    (reading : ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.reads read byte value)
    (allocation : byte.allocation=2)
    (readsFrom : matrixRF p profile initial a b pre byte source read) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  let e := matrixObserved p profile initial a b pre
  let w := matrixMemoryWitness p profile initial a b pre
  have complete := matrix_observed_complete p profile initial a b pre
  obtain ⟨site,member,byteEq,valueEq,here⟩ :=
    matrix_output_read_observer p profile initial a b pre w read byte value reading allocation
  subst byte
  subst value
  have physicalEq : site.physical=⟨2,site.physical.offset⟩ :=
    congrArg₂ PhysicalByte.mk allocation rfl
  by_cases inside : site.physical.offset < 2048
  · let outputByte : Fin 2048 := ⟨site.physical.offset,inside⟩
    obtain ⟨write,writtenValue,writing⟩ := graph_output_byte_has_write p profile initial a b pre e w complete outputByte
    have actualWriting : (w.graph e).toByteGraph.writes write site.physical writtenValue := by
      exact physicalEq.symm ▸ writing
    obtain ⟨tag⟩ := graph_tagged_output_write p profile initial a b pre e w complete
      write site.physical writtenValue actualWriting allocation
    have canonicalTag : TaggedOutputWrite p profile initial e w write ⟨2,outputByte.val⟩ writtenValue := by
      exact physicalEq ▸ tag
    have byteValue := matrix_tagged_output_byte_value p profile initial a b pre w write outputByte writtenValue canonicalTag
    have observedValue : e.observed site.physical=writtenValue := by
      change (if output : site.physical.allocation=2 ∧ site.physical.offset < 2048 then
        matrixByte .f32 false 64 8 (product p a b) ⟨site.physical.offset,output.2⟩ else initial site.physical)=writtenValue
      rw [dif_pos ⟨allocation,inside⟩]
      exact byteValue.symm
    obtain ⟨operation,found,access,selected,physical⟩ := actualWriting
    have global := graph_write_to_C_is_global p profile initial a b pre e complete w
      write operation access found selected site.physical writtenValue allocation physical
    have visible := global_store_cause_to_observer p profile initial a b pre e complete w write read
      operation access found selected global site member here writtenValue physical
    have actualWriting : (w.graph e).toByteGraph.writes write site.physical writtenValue :=
      ⟨operation,found,access,selected,physical⟩
    have interval : ∀ other otherValue,(w.graph e).toByteGraph.writes other site.physical otherValue →
        other=write ∨ w.cause e site.physical other write ∨ w.cause e site.physical read other := by
      intro other otherValue written
      obtain ⟨otherTag⟩ := graph_tagged_output_write p profile initial a b pre e w complete
        other site.physical otherValue written allocation
      exact Or.inl (otherTag.same_write_from_program_points tag
        (graph_source_unique_program_points p profile initial a b pre e complete w))
    have sourceEq := matrix_memory_source_of_current_interval p profile initial a b pre site.physical read write
      writtenValue source actualWriting visible interval readsFrom
    rw [sourceEq,observedValue]
    exact actualWriting
  · have absent : ∀ write writtenValue,¬(w.graph e).toByteGraph.writes write site.physical writtenValue := by
      intro write writtenValue written
      obtain ⟨tag⟩ := graph_tagged_output_write p profile initial a b pre e w complete
        write site.physical writtenValue written allocation
      have position := congrArg PhysicalByte.offset tag.position
      have index : tag.index.val < 4 := by rw [←tag.size];exact tag.index.isLt
      have row := (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).row.isLt
      have column := (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).column.isLt
      change (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).column.val < 8 at column
      dsimp only at position
      omega
    have sourceEq := matrix_memory_initial_source_of_no_writers p profile initial a b pre
      site.physical read source absent readsFrom
    rw [sourceEq]
    change initial site.physical=e.observed site.physical
    change initial site.physical=(if output : site.physical.allocation=2 ∧ site.physical.offset < 2048 then
      matrixByte .f32 false 64 8 (product p a b) ⟨site.physical.offset,output.2⟩ else initial site.physical)
    simp only [inside,and_false,↓reduceDIte]

#print axioms matrix_tagged_output_byte_value
#print axioms matrix_memory_output_value
end HopperMatmulParam.Witness
