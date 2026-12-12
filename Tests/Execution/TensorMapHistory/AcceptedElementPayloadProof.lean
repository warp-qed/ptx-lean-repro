import Tests.Execution.TensorMapHistory.ConsumerElementDataSourceProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual constructor/read evidence for one literal TMA input element.
The actual event-local layout maps every source byte into persistent tensor2.
No payload value,Oracle choice or expected output is assumed. -/
theorem actual_tensor_element_read_byte (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (id : Nat) (slot : Fin 2)
    (payload : EncodedScalar) (width : payload.size=8) (access : MemoryAccess SymbolicByte)
    (made : makeMemoryAccess (memory 1) (thread 1) .global (BitVec.ofNat 64 (1024+8*slot.val)) payload=.ok access)
    (found : (witness.graph (.stream trace memoryPlan)).memory? id=
      some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some access,none⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt id=memoryPlan.layout trace 1 (memory 1).layout)
    (byte : Fin 8) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.reads id ⟨2,8*slot.val+byte.val⟩
      (payload.bytes (byte.cast width.symm)) := by
  obtain ⟨address,resolved,space,base,size,values,_⟩:=makeMemoryAccess_sound (memory 1) (thread 1) .global
    (BitVec.ofNat 64 (1024+8*slot.val)) payload payload.size access made
  have actualAddress : address=⟨.global 0,BitVec.ofNat 64 (1024+8*slot.val)⟩ := by
    have expected : (memory 1).addressing.resolve (thread 1) .global (BitVec.ofNat 64 (1024+8*slot.val))=
        some ⟨.global 0,BitVec.ofNat 64 (1024+8*slot.val)⟩ := by
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,AddressModel.truncate64_eq,thread,geometry,coord,LaunchGeometry.threadId]
    exact Option.some.inj (resolved.symm.trans expected)
  subst address
  let index : Fin access.footprint.size:=⟨byte.val,by have bound:=byte.isLt;omega⟩
  have localMap : (memory 1).layout (access.footprint.byteAt index)=some ⟨2,8*slot.val+byte.val⟩ := by
    simp only [Footprint.byteAt,space,base]
    fin_cases slot <;> fin_cases byte <;> rfl
  have actualMap : (witness.graph (.stream trace memoryPlan)).layoutAt id (access.footprint.byteAt index)=some ⟨2,8*slot.val+byte.val⟩ := by
    rw [layout]
    unfold SequentialMemoryPlan.layout
    rw [localMap]
    exact arbitrary_persistent_resolution trace 1 ⟨2,8*slot.val+byte.val⟩ (by change 2<3;decide)
  have readByte : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads id ⟨2,8*slot.val+byte.val⟩ (access.payload index):=
    ⟨_,found,access,rfl,access.footprint.byteAt index,access.atAddress_byteAt index,actualMap⟩
  have value:=access.payload_apply_of_heq payload.bytes size values index
  have sameIndex : index.cast size=byte.cast width.symm:=Fin.ext rfl
  rw [sameIndex] at value
  rw [value] at readByte
  exact readByte

/-- Original memory laws determine the complete encoded TMA payload of
this actual input element from the original first/second input words. -/
theorem accepted_tensor_element_payload (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (slot : Fin 2) (payload : EncodedScalar) (width : payload.size=8)
    (access : MemoryAccess SymbolicByte)
    (made : makeMemoryAccess (memory 1) (thread 1) .global (BitVec.ofNat 64 (1024+8*slot.val)) payload=.ok access)
    (found : (witness.graph (.stream trace memoryPlan)).memory? id=
      some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some access,none⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt id=memoryPlan.layout trace 1 (memory 1).layout) :
    payload=⟨8,by decide,integerBytes 8 (if slot.val=0 then first else second)⟩ := by
  have values (byte : Fin 8) : payload.bytes (byte.cast width.symm)=
      integerBytes 8 (if slot.val=0 then first else second) byte := by
    have reading:=actual_tensor_element_read_byte profile trace witness id slot payload width access made found layout byte
    let offset : Fin 16:=⟨8*slot.val+byte.val,by have left:=slot.isLt;have right:=byte.isLt;omega⟩
    have value:=accepted_new_tensor_input_byte profile first second trace complete witness constraints offset id _ reading
    dsimp only [offset] at value
    fin_cases slot <;> fin_cases byte <;> exact value
  rcases payload with ⟨size,positive,bytes⟩
  change size=8 at width
  subst size
  have sameBytes : bytes=integerBytes 8 (if slot.val=0 then first else second):=funext values
  cases sameBytes
  rfl

#print axioms actual_tensor_element_read_byte
#print axioms accepted_tensor_element_payload
end PTX.Model.Tests.TensorMapHistory
