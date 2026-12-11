import Common.Proof.Execution.Memory.VectorMemoryRules
namespace PTX.Model.Tests.VectorMemoryExecution
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

private theorem test_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α)=.error fault := rfl

def reverseOrder : EventOrder 2 :=
  ⟨fun i=>⟨1-i.val,by omega⟩,by intro x y h;apply Fin.ext;have hx:=x.isLt;have hy:=y.isLt;have hh:=congrArg Fin.val h;change 1-x.val=1-y.val at hh;omega⟩

theorem reverse_order_keeps_component_identity :
    (reverseOrder.rank ⟨1,by decide⟩).val <
      (reverseOrder.rank ⟨0,by decide⟩).val := by decide

def orderOracle : Oracle := fun _=>.permutation 2 reverseOrder

def environment : MemoryEnvironment :=
  {addressing:=⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,
    layout:=fun a=>some ⟨0,a.offset.toNat⟩}

def initial : MachineState := {registers:=fun _=>some (.bits 32 7)}
def store : VectorStore :=
  ⟨.v2,.unsigned .w32,.global,⟨.weak,none,.generic⟩,
    fun i=>.register i.val,⟨.immediate (.bits 64 4),0⟩⟩

/-- Address 4 is scalar-u32 aligned, but not v2.u32 aligned.
The interpreter must reject the entire instruction before emitting accesses. -/
theorem scalar_alignment_does_not_validate_vector (g : LaunchGeometry) (t : ThreadCoord g) :
    initial.evalVectorStore g t environment orderOracle store=
      .error (.memory "misaligned memory access") := by
  classical
  simp [test_throw,Fin.cases,Fin.induction,Fin.induction.go,bind,pure,Except.bind,Except.pure,evalVectorStore,store,initial,ordinaryVectorComponentType,
    OrdinaryVectorCount.lanes,memoryPointer,pointerBits,operand,
    readEventOrder,orderOracle,traverseFin,requireTransferType,ScalarType.acceptsRegister,requireType,ScalarType.accepts,
    ScalarType.memoryBytes,IntegerWidth.bytes,IntegerWidth.bits,
    encodeMemoryValue,encodeBitScalar,encodeInteger,vectorValidationPayload,
    makeMemoryAccess,environment,AddressModel.resolve,AddressModel.directTarget,
    AddressWidths.forSpace,AddressWidth.truncate,AddressWidth.bits]

#print axioms scalar_alignment_does_not_validate_vector
#print axioms reverse_order_keeps_component_identity
end PTX.Model.Tests.VectorMemoryExecution
