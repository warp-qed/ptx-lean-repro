import Common.Proof.Relations.UniformProxyTransferRules

namespace PTX.Model.ExecutionGraph

/-- Transfer ALL existing integrated proxy/completion branches to another
actual common virtual byte. The sole ranged destination is kept separate.
Every original identity,wait,matching,scope and completion guard is retained. -/
theorem wgmmaAwareProxyPreserved_transfer_without_tensormap_destination
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (oldByte byte : PhysicalByte) (x y : Nat) (address : ByteAddress)
    (source : graph.accessesAddress x address byte) (destination : graph.accessesAddress y address byte)
    (notTensorMap : ¬graph.memoryProxy y .tensormap)
    (preserved : graph.wgmmaAwareProxyPreserved barriers mbarriers oldByte x y) :
    graph.wgmmaAwareProxyPreserved barriers mbarriers byte x y := by
  let base:=graph.wgmmaAwareBaseCausality barriers mbarriers
  have transitive : Rel.Transitive base:=by intro a b c first last;exact Rel.tc_trans first last
  rcases preserved with ordinary | bulk | group | copy | bulkWgmma | copyWgmma | wgmma | descriptor
  · have result:=graph.proxyPreservedBaseFor_transfer_without_tensormap_destination
      valid wellFormed base transitive oldByte byte x y address source destination notTensorMap ordinary
    exact (Or.inl result)
  · obtain ⟨wait,ax,ay,completed,_,_,sourceProxy,targetProxy,leg⟩:=bulk
    have result : graph.bulkCompletionCause mbarriers base byte x y :=
      ⟨wait,address,address,completed,source,destination,sourceProxy,targetProxy,
        Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait y ax ay leg⟩⟩
    exact (Or.inr (Or.inl result))
  · obtain ⟨wait,point,record,ax,ay,actual,family,completed,_,_,visible,targetProxy,leg⟩:=group
    have result : graph.bulkGroupCompletionCause base byte x y :=
      ⟨wait,point,record,address,address,actual,family,completed,source,destination,visible,targetProxy,
        Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait y ax ay leg⟩⟩
    exact (Or.inr (Or.inr (Or.inl result)))
  · obtain ⟨wait,ax,ay,completed,_,_,sourceProxy,targetProxy,leg⟩:=copy
    have result : graph.copyMBarrierCause mbarriers base byte x y :=
      ⟨wait,address,address,completed,source,destination,sourceProxy,targetProxy,
        Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait y ax ay leg⟩⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inl result))))
  · obtain ⟨wait,operation,ax,ay,completed,reading,_,_,sourceProxy,path⟩:=bulkWgmma
    have result : graph.bulkToWgmmaCause mbarriers base byte x y := by
      refine ⟨wait,operation,address,address,completed,reading,source,destination,sourceProxy,?_⟩
      rcases path with ⟨cta,leg⟩ | ⟨fence,leg,bridge⟩
      · exact Or.inl ⟨cta,Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait operation ax ay leg⟩⟩
      · exact Or.inr ⟨fence,
          Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait fence ax ay leg⟩,
          graph.destinationProxyBridge_transfer valid wellFormed base oldByte byte fence y
            .async address destination bridge⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl result)))))
  · obtain ⟨wait,operation,fence,ax,ay,completed,reading,_,_,sourceProxy,leg,bridge⟩:=copyWgmma
    have result : graph.copyMBarrierToWgmmaCause mbarriers base byte x y :=
      ⟨wait,operation,fence,address,address,completed,reading,source,destination,sourceProxy,
        Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait fence ax ay leg⟩,
        graph.destinationProxyBridge_transfer valid wellFormed base oldByte byte fence y
          .async address destination bridge⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl result))))))
  · obtain ⟨operation,wait,point,record,ax,ay,reading,actual,family,mode,completed,_,_,targetProxy,leg⟩:=wgmma
    have result : graph.wgmmaGroupCompletionCause base byte x y :=
      ⟨operation,wait,point,record,address,address,reading,actual,family,mode,completed,source,destination,targetProxy,
        Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait y ax ay leg⟩⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl result)))))))
  · obtain ⟨wait,ax,ay,completed,_,_,targetProxy,leg⟩:=descriptor
    have result : graph.tmaDescriptorCompletionCause mbarriers base byte x y :=
      ⟨wait,address,address,completed,source,destination,targetProxy,
        Or.inl ⟨rfl,graph.genericProxyLeg_base base transitive wait y ax ay leg⟩⟩
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr result)))))))

/-- The final Observation-prefix construction also transfers: its complete
interval/proxy preservation supplies the same common address at the middle.
This neither makes final causality transitive nor changes any async rule. -/
theorem wgmmaAwareCause_transfer_without_tensormap_destination
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (oldByte byte : PhysicalByte) (x y : Nat) (address : ByteAddress)
    (source : graph.accessesAddress x address byte) (destination : graph.accessesAddress y address byte)
    (notTensorMap : ¬graph.memoryProxy y .tensormap)
    (cause : graph.wgmmaAwareCause barriers mbarriers oldByte x y)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.wgmmaAwareCause barriers mbarriers byte x y := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph SymbolicByte := ⟨events,layout,initial,rf,co,sc,none⟩

  rcases cause with preserved | ⟨middle,observation,preserved⟩
  · exact Or.inl (graph.wgmmaAwareProxyPreserved_transfer_without_tensormap_destination
      valid wellFormed barriers mbarriers oldByte byte x y address source destination notTensorMap preserved)
  · have middleAccess:=(graph.observation_accessesAddress_iff x middle address byte observation
      (fun id operation _ found=>wellFormed id operation found)).mp source
    exact Or.inr ⟨middle,observation,
      graph.wgmmaAwareProxyPreserved_transfer_without_tensormap_destination
        valid wellFormed barriers mbarriers oldByte byte middle y address
        middleAccess destination notTensorMap preserved⟩

/-- Actual fully overlapping accesses derive transfer at EVERY conflict
byte,with all current fences and completion protocols still available.
The exceptional ranged tensormap destination is not silently dropped. -/
theorem uniform_cause_transfer_without_tensormap_destination
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (uniform : graph.toByteGraph.uniformSize x y)
    (notTensorMap : ¬graph.memoryProxy y .tensormap)
    (byte : PhysicalByte) (conflict : graph.toByteGraph.conflictAt byte x y)
    (ordered : ByteGraph.ByteUnionCause (graph.wgmmaAwareCause barriers mbarriers) x y)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.wgmmaAwareCause barriers mbarriers byte x y := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph SymbolicByte := ⟨events,layout,initial,rf,co,sc,none⟩

  obtain ⟨oldByte,cause⟩:=ordered
  obtain ⟨address,source,destination⟩:=graph.uniform_conflict_common_address byte x y uniform conflict
  exact graph.wgmmaAwareCause_transfer_without_tensormap_destination valid wellFormed
    barriers mbarriers oldByte byte x y address source destination notTensorMap cause

#print axioms wgmmaAwareProxyPreserved_transfer_without_tensormap_destination
#print axioms wgmmaAwareCause_transfer_without_tensormap_destination
#print axioms uniform_cause_transfer_without_tensormap_destination
end PTX.Model.ExecutionGraph

namespace PTX.Model.ConsistencyWitness
variable {kernel : KernelLaunch}

/-- The actual common execution supplies all shape and fence-record premises.
No Kernel Pre,Consistent,Complete,absence-of-async or noMixed assumption. -/
theorem uniform_cause_transfer_without_tensormap_destination
    (witness : ConsistencyWitness) (execution : ObservedExecution kernel)
    (x y : Nat) (uniform : (witness.graph execution).toByteGraph.uniformSize x y)
    (notTensorMap : ¬(witness.graph execution).memoryProxy y .tensormap)
    (byte : PhysicalByte) (conflict : (witness.graph execution).toByteGraph.conflictAt byte x y)
    (ordered : ByteGraph.ByteUnionCause (witness.cause execution) x y) :
    witness.cause execution byte x y := by
  exact (witness.graph execution).uniform_cause_transfer_without_tensormap_destination
    execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1)
    witness.barriers witness.mbarriers x y uniform notTensorMap byte conflict ordered

#print axioms uniform_cause_transfer_without_tensormap_destination
end PTX.Model.ConsistencyWitness
