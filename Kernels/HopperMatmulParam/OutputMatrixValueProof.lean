import Kernels.HopperMatmulParam.TaggedOutputWriteProof
import Kernels.HopperMatmulParam.MatrixPrefixProductProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem graph_output_writes_identical
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (first last : Nat) (byte : PhysicalByte) (firstValue lastValue : SymbolicByte)
    (firstWrite : (w.graph e).toByteGraph.writes first byte firstValue)
    (lastWrite : (w.graph e).toByteGraph.writes last byte lastValue)
    (allocation : byte.allocation=2) : first=last := by
  obtain ⟨left⟩:=graph_tagged_output_write p profile initial a b pre e w complete
    first byte firstValue firstWrite allocation
  obtain ⟨right⟩:=graph_tagged_output_write p profile initial a b pre e w complete
    last byte lastValue lastWrite allocation
  exact left.same_write right constraints

theorem output_observer_untainted
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (read : Nat) (site : GlobalObservationSite) (member : site∈e.domain.sites)
    (here : (w.graph e).event? read=some
      (observerEvent (geometry p).launch site (e.observed site.physical)))
    (allocation : site.physical.allocation=2) :
    ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read site.physical := by
  rintro (⟨write,value,written,race,uniform⟩ | ⟨first,last,firstValue,lastValue,firstWrite,lastWrite,race,uniform⟩)
  · exact (observer_operation_no_race p profile initial a b pre e complete w read site member here write).1 race
  · have same:=graph_output_writes_identical p profile initial a b pre e w constraints complete
      first last site.physical firstValue lastValue firstWrite lastWrite allocation
    obtain ⟨byte,conflict,rest⟩:=race
    exact conflict.1 same

theorem matrix_byte_row_major
    (matrix : Matrix 64 8) (byte : Fin 2048) (row : Fin 64) (column : Fin 8) (index : Fin 4)
    (position : byte.val=4*(row.val*8+column.val)+index.val) :
    matrixByte .f32 false 64 8 matrix byte=realBytes .f32 (matrix row column) index := by
  have cell : byte.val/4=row.val*8+column.val := by omega
  have rowEq : byte.val/4/8=row.val := by have inside:=column.isLt;omega
  have columnEq : byte.val/4%8=column.val := by have inside:=column.isLt;omega
  have byteEq : byte.val%4=index.val := by have inside:=index.isLt;omega
  dsimp only [matrixByte,FloatFormat.bytes,Bool.false_eq_true,reduceIte]
  apply congrArg₂ (realBytes .f32)
  · exact congrArg₂ matrix (Fin.ext rowEq) (Fin.ext columnEq)
  · exact Fin.ext byteEq

theorem TaggedOutputWrite.unique_value
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {id : Nat} {byte : PhysicalByte} {value : SymbolicByte}
    (tag : TaggedOutputWrite p profile initial e w id byte value)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ∀ other,(w.graph e).toByteGraph.writes id byte other → other=value := by
  intro other written
  obtain ⟨operation,found,access,selected,physical⟩:=written
  change (w.graph e).memory? id=some operation at found
  have operationEq:=Option.some.inj (found.symm.trans tag.found)
  subst operation
  have accessEq : access=tag.access:=(Option.some.inj selected).symm
  subst access
  obtain ⟨index,layout,payload⟩:=tag.access.atPhysical_iff_index _ byte other |>.mp physical
  have actual:=actual_output_store_byte_position p initial a b pre tag.thread tag.element
    (tag.snapshot.values tag.element) tag.access tag.made index
  have position:=Option.some.inj (layout.symm.trans actual)
  have offset:=congrArg PhysicalByte.offset (position.symm.trans tag.position)
  dsimp only at offset
  have same : index=tag.index:=Fin.ext (by omega)
  subst index
  obtain ⟨oldIndex,oldLayout,oldValue⟩:=tag.access.atPhysical_iff_index _ byte value |>.mp tag.physical
  have oldActual:=actual_output_store_byte_position p initial a b pre tag.thread tag.element
    (tag.snapshot.values tag.element) tag.access tag.made oldIndex
  have oldPosition:=Option.some.inj (oldLayout.symm.trans oldActual)
  have oldOffset:=congrArg PhysicalByte.offset (oldPosition.symm.trans tag.position)
  dsimp only at oldOffset
  have oldSame : oldIndex=tag.index:=Fin.ext (by omega)
  subst oldIndex
  exact payload.symm.trans oldValue

theorem TaggedOutputWrite.matrix_byte_value
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {id : Nat} {byte : Fin 2048} {value : SymbolicByte}
    (tag : TaggedOutputWrite p profile initial e w id ⟨2,byte.val⟩ value)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (copies : SourceCopyInventory p profile initial e w) :
    value=matrixByte .f32 false 64 8 (product p a b) byte := by
  obtain ⟨source⟩:=graph_source_thread_inventory p profile initial a b pre e w admitted complete tag.thread tag.snapshot
  have registers:=RawExecutionSnapshot.original_matrix_accumulators p profile initial a b pre e w constraints
    admitted complete producerSnapshot copies tag.thread tag.snapshot source tag.element
  have actual : tag.snapshot.loopFinal.registers (30+tag.element.val)=some (.real .f32
      (product p a b
        (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).row
        (wgmma64C multiplySpec.n (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).column)) := by
    exact registers.trans (congrArg (fun value=>some (Scalar.real .f32 value))
      (matrix_prefix_eq_product p a b _ _))
  have valueEq := (Scalar.real.inj (Option.some.inj ((tag.snapshot.loopValues tag.element).symm.trans actual))).2
  have position:=congrArg PhysicalByte.offset tag.position
  change byte.val=4*((wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).row.val*8+
    (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId tag.thread)) tag.element).column.val)+tag.index.val at position
  rw [tag.payload,valueEq]
  exact (matrix_byte_row_major (product p a b) byte _ _ (tag.index.cast tag.size) position).symm

#print axioms output_observer_untainted
#print axioms TaggedOutputWrite.unique_value
#print axioms TaggedOutputWrite.matrix_byte_value
end HopperMatmulParam
