import Tests.Execution.TensorMapHistory.EventOrdinalProof
import Tests.Execution.TensorMapHistory.WriteBytesProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def readFacet (event : Event SymbolicByte) : Option (MemoryAccess SymbolicByte) :=
  event.memory?.bind (fun operation=>operation.read)

theorem producer_read_facet (id : Nat) (access : MemoryAccess SymbolicByte)
    (selected : projectionAt readFacet producerCore id=some access) :
    (id=2 ∧ access=parameterAccess 0 ⟨0,by decide⟩) ∨
      (id=3 ∧ access=parameterAccess 0 ⟨1,by decide⟩) ∨
      (id=4 ∧ access=descriptorAccess oldMap) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))) <;>
    simp_all [projectionAt,readFacet,Event.memory?,MachineState.TensorMapReplaceData.readOperation,
      replacement,producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
    producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
    MachineState.emitMemory,MachineState.write]

theorem consumer_read_facet (first second : BitVec 64) (id : Nat) (access : MemoryAccess SymbolicByte)
    (selected : projectionAt readFacet (consumerCore first second) id=some access) :
    (id=2 ∧ access=parameterAccess 1 ⟨0,by decide⟩) ∨
      (id=9 ∧ access=descriptorAccess newMap) ∨
      (id=10 ∧ access=sourceAccess ⟨0,by decide⟩ first) ∨
      (id=12 ∧ access=sourceAccess ⟨1,by decide⟩ second) ∨
      (id=16 ∧ access=sharedAccess ⟨0,by decide⟩ first) ∨
      (id=17 ∧ access=sharedAccess ⟨1,by decide⟩ second) := by
  rcases id with  _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | (restIndex))))))))))))))))))))) <;>
    simp_all [projectionAt,readFacet,Event.memory?,consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]

def CoreRead (id : Nat) (first second : BitVec 64) (access : MemoryAccess SymbolicByte) : Prop :=
  (id=2 ∧ access=parameterAccess 0 ⟨0,by decide⟩) ∨
  (id=3 ∧ access=parameterAccess 0 ⟨1,by decide⟩) ∨
  (id=4 ∧ access=descriptorAccess oldMap) ∨
  (id=171 ∧ access=parameterAccess 1 ⟨0,by decide⟩) ∨
  (id=178 ∧ access=descriptorAccess newMap) ∨
  (id=179 ∧ access=sourceAccess ⟨0,by decide⟩ first) ∨
  (id=181 ∧ access=sourceAccess ⟨1,by decide⟩ second) ∨
  (id=185 ∧ access=sharedAccess ⟨0,by decide⟩ first) ∨
  (id=186 ∧ access=sharedAccess ⟨1,by decide⟩ second)

/-- Every read of the common history is either one of the real source
instruction facets or a real synchronized Observer, with its actual bytes. -/
theorem actual_read_facet (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (access : MemoryAccess SymbolicByte)
    (selected : ((w.graph (.stream (history profile first second) memoryPlan)).memory? id).bind
      (fun operation=>operation.read)=some access) :
    CoreRead id first second access ∨
      ∃ site∈globalSites,9 ≤ id ∧ access=⟨singletonFootprint site.address,
        fun _=>proposedOutput first second site.physical⟩ := by
  cases found : (w.graph (.stream (history profile first second) memoryPlan)).event? id with
  | none=>simp [ExecutionGraph.memory?,found] at selected
  | some event=>
    have facet : readFacet event=some access:=by
      change (event.memory?.bind (fun operation=>operation.read))=some access
      simpa only [ExecutionGraph.memory?,found,Option.bind_some] using selected
    rcases actual_event_partition w profile first second id event found with
      ⟨_,core⟩ | ⟨lower,_,observed⟩ | ⟨lower,_,core⟩ | ⟨lower,observed⟩
    · have actual : projectionAt readFacet producerCore id=some access:=by
        simp only [projectionAt,core,Option.bind_some,facet]
      rcases producer_read_facet id access actual with ⟨index,value⟩ | ⟨index,value⟩ | ⟨index,value⟩
      · exact Or.inl (Or.inl ⟨index,value⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨index,value⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨index,value⟩)))
    · obtain ⟨site,member,rfl⟩:=List.mem_map.mp observed
      have accessEqual : access=⟨singletonFootprint site.address,fun _=>proposedOutput first second site.physical⟩:=by
        simpa only [readFacet,observerEvent,Event.memory?,Option.bind_some,Option.some.injEq,producerObserved,consumerObserved] using facet.symm
      exact Or.inr ⟨site,member,lower,accessEqual⟩
    · have actual : projectionAt readFacet (consumerCore first second) (id-169)=some access:=by
        simp only [projectionAt,core,Option.bind_some,facet]
      rcases consumer_read_facet first second _ access actual with ⟨index,value⟩ | ⟨index,value⟩ |
        ⟨index,value⟩ | ⟨index,value⟩ | ⟨index,value⟩ | ⟨index,value⟩
      · have globalIndex : id=171:=by omega
        subst id;subst access
        exact Or.inl (by simp [CoreRead])
      · have globalIndex : id=178:=by omega
        subst id;subst access
        exact Or.inl (by simp [CoreRead])
      · have globalIndex : id=179:=by omega
        subst id;subst access
        exact Or.inl (by simp [CoreRead])
      · have globalIndex : id=181:=by omega
        subst id;subst access
        exact Or.inl (by simp [CoreRead])
      · have globalIndex : id=185:=by omega
        subst id;subst access
        exact Or.inl (by simp [CoreRead])
      · have globalIndex : id=186:=by omega
        subst id;subst access
        exact Or.inl (by simp [CoreRead])
    · obtain ⟨site,member,rfl⟩:=List.mem_map.mp observed
      have accessEqual : access=⟨singletonFootprint site.address,fun _=>proposedOutput first second site.physical⟩:=by
        simpa only [readFacet,observerEvent,Event.memory?,Option.bind_some,Option.some.injEq,producerObserved,consumerObserved] using facet.symm
      exact Or.inr ⟨site,member,by omega,accessEqual⟩

#print axioms actual_read_facet
end PTX.Model.Tests.TensorMapHistory
