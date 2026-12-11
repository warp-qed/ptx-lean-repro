import Tests.Execution.TensorMapHistory.CauseOrderProof
import Common.Proof.Execution.Memory.MemoryAccessRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def writeFacet (event : Event SymbolicByte) : Option (MemoryAccess SymbolicByte) :=
  event.memory?.bind (fun operation=>operation.write)

theorem producer_write_facet (id : Nat) (access : MemoryAccess SymbolicByte)
    (selected : projectionAt writeFacet producerCore id=some access) :
    id=5 ∧ access=descriptorAccess newMap := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))) <;>
    simp_all [projectionAt,writeFacet,Event.memory?,MachineState.TensorMapReplaceData.writeOperation,
      replacement,producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
    producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
    MachineState.emitMemory,MachineState.write]
  exact selected.symm

theorem consumer_write_facet (first second : BitVec 64) (id : Nat) (access : MemoryAccess SymbolicByte)
    (selected : projectionAt writeFacet (consumerCore first second) id=some access) :
    (id=11 ∧ access=sharedAccess ⟨0,by decide⟩ first) ∨
      (id=13 ∧ access=sharedAccess ⟨1,by decide⟩ second) := by
  rcases id with  _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | (restIndex))))))))))))))))))))) <;>
    simp_all [projectionAt,writeFacet,Event.memory?,consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]

theorem actual_write_facet (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (access : MemoryAccess SymbolicByte)
    (selected : ((w.graph (.stream (history profile first second) memoryPlan)).memory? id).bind
      (fun operation=>operation.write)=some access) :
    (id=5 ∧ access=descriptorAccess newMap) ∨
      (id=180 ∧ access=sharedAccess ⟨0,by decide⟩ first) ∨
      (id=182 ∧ access=sharedAccess ⟨1,by decide⟩ second) := by
  have projected : projectionAt writeFacet
      (w.graph (.stream (history profile first second) memoryPlan)).events id=some access := by
    change ((w.graph (.stream (history profile first second) memoryPlan)).events[id]?.bind
      (fun event=>event.memory?.bind (fun operation=>operation.write)))=some access
    simpa only [ExecutionGraph.memory?,ExecutionGraph.event?,Option.bind_assoc] using selected
  rw [actual_history_projection writeFacet (by intros;rfl)] at projected
  split at projected
  · exact Or.inl (producer_write_facet id access projected)
  · split at projected
    · cases projected
    · split at projected
      · rcases consumer_write_facet first second _ access projected with ⟨index,value⟩ | ⟨index,value⟩
        · exact Or.inr (Or.inl ⟨by omega,value⟩)
        · exact Or.inr (Or.inr ⟨by omega,value⟩)
      · cases projected

#print axioms actual_write_facet
end PTX.Model.Tests.TensorMapHistory
