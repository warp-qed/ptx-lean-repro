import Kernels.HopperMatmul.TmaTransferCompletionProof
import Kernels.HopperMatmul.RefillTransferProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def roleTransferBytes (role : Fin 2) : Nat := if role.val=0 then 2048 else 256

theorem original_map_transfer_bytes (p : Params) (role : Fin 2) :
    (originalTensorMap p role).transferBytes=roleTransferBytes role := by
  fin_cases role <;>
    simp [originalTensorMap,roleTransferBytes,aMap,bMap,tileMap,
      TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]

theorem initial_tma_completion_address
    (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (stage role : Fin 2) (map : TensorMap2D) :
    state.mbarrierAddress (geometry p) thread (memory p)
      ⟨(initialTmaSpec stage role).barrierSpace,(initialTmaSpec stage role).barrier,
        .release,.cluster,.completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=
      .ok (objectAddress p thread stage) := by
  apply actual_object_address p thread stage state _ rfl
  · change Except.ok ((barrierPointer stage).setWidth 64+0)=_
    simp
  · simp [MBarrierInstruction.targetOwnerValid,initialTmaSpec]

theorem refill_tma_completion_address
    (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (counter : BitVec 32) (role : Fin 2) (map : TensorMap2D)
    (register : state.registers 13=some (.bits 32 (barrierWord counter))) :
    state.mbarrierAddress (geometry p) thread (memory p)
      ⟨(refillTmaSpec role).barrierSpace,(refillTmaSpec role).barrier,
        .release,.cluster,.completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=
      .ok (objectAddress p thread (stageIndex counter)) := by
  apply actual_object_address p thread (stageIndex counter) state _ rfl
  · simp [refillTmaSpec,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,register,(stage_pointers counter).2.2,
      pure,Except.pure,bind,Except.bind]
  · simp [MBarrierInstruction.targetOwnerValid,refillTmaSpec]

/-- Actual issue and implicit completion on the source-selected object.
This is a proof postcondition, never a new acceptance condition or Pre field. -/
def SourceCopyCompletion {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (clock : Nat) (stage role : Fin 2) : Prop :=
  ∃ issue complete,
    (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,clock,0,0⟩,
        ⟨⟨(geometry p).threadId thread,clock,0⟩,
          .mbarrier (objectAddress p thread stage) (roleTransferBytes role)⟩) ∧
    (w.graph e).event? complete=some
      ⟨.asynchronous ((geometry p).threadId thread) clock 0
          (2*(originalTensorMap p role).elements+1),
        .mbarrier ⟨objectAddress p thread stage,.release,.cluster,
          .update (.completeTx (roleTransferBytes role)) none⟩⟩ ∧
    (w.graph e).bulkCompleteTxOf issue complete

theorem TmaTransfer.initial_source_completion
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (stage role : Fin 2)
    (transfer : TmaTransfer p thread (e.execution.oracle thread) (initialTmaSpec stage role) state next)
    (knownMap : MachineState.readTensorMap2D (e.execution.oracle thread) state.query=
      .ok (originalTensorMap p role))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    SourceCopyCompletion e w thread state.instruction stage role := by
  obtain ⟨barrier,issue,complete,address,issueHere,completeHere,own⟩:=
    transfer.own_completion_in_same_graph e w thread state next _ _ knownMap inThread
  have barrierEq:=Except.ok.inj (address.symm.trans
    (initial_tma_completion_address p thread state stage role _))
  subst barrier
  refine ⟨issue,complete,?_,?_,own⟩
  · simp only [ExecutionGraph.asyncIssue?,issueHere,original_map_transfer_bytes]
  · simpa only [original_map_transfer_bytes] using completeHere

theorem TmaTransfer.refill_source_completion
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (counter : BitVec 32) (role : Fin 2)
    (transfer : TmaTransfer p thread (e.execution.oracle thread) (refillTmaSpec role) state next)
    (knownMap : MachineState.readTensorMap2D (e.execution.oracle thread) state.query=
      .ok (originalTensorMap p role))
    (register : state.registers 13=some (.bits 32 (barrierWord counter)))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    SourceCopyCompletion e w thread state.instruction (stageIndex counter) role := by
  obtain ⟨barrier,issue,complete,address,issueHere,completeHere,own⟩:=
    transfer.own_completion_in_same_graph e w thread state next _ _ knownMap inThread
  have barrierEq:=Except.ok.inj (address.symm.trans
    (refill_tma_completion_address p thread state counter role _ register))
  subst barrier
  refine ⟨issue,complete,?_,?_,own⟩
  · simp only [ExecutionGraph.asyncIssue?,issueHere,original_map_transfer_bytes]
  · simpa only [original_map_transfer_bytes] using completeHere

#print axioms original_map_transfer_bytes
#print axioms initial_tma_completion_address
#print axioms refill_tma_completion_address
#print axioms TmaTransfer.initial_source_completion
#print axioms TmaTransfer.refill_source_completion
end HopperMatmul
