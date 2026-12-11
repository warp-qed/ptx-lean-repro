import Common.Proof.Correspondence.OperationProxyAddressSpecification

namespace PTX.Model.ExecutionGraph

/-- Operation-address presentation of every currently integrated propagation
route. Guards refer to actual events,scopes,waits,identity/matching and
virtual addresses. No byte cause,byte projection or runtime *Cause helper
occurs in these constructors. Protocol/metadata correspondence remains
a separate semantic audit;this alone does not certify the full ISA. -/
inductive OperationPreservedRoute (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (base : Rel Nat)
    (ax ay : ByteAddress) (x y : Nat)
    (synchronization : Rel Nat := graph.completionSW) : Prop where
  | bidirectional (px py : Proxy)
      (source : graph.memoryProxy x px) (target : graph.memoryProxy y py)
      (path : graph.OperationProxyPath base ax ay px py x y)
  | directional (release acquire : Nat)
      (source : graph.memoryProxy x .generic) (target : graph.memoryProxy y .tensormap)
      (fences : graph.directionalProxyFences release acquire ax ay)
      (cta : graph.sameCTA acquire y) (before : base x release)
      (communication : graph.directionalProxyCommunication base release acquire)
      (aliasPath : graph.directionalProxyAliasPath base x release acquire ax ay)
      (after : base acquire y)
  | api (px py : Proxy) (first last : Nat)
      (source : graph.memoryProxy x px) (target : graph.memoryProxy y py)
      (notTensor : py≠.tensormap) (before : Rel.optional base x first)
      (completion : synchronization first last) (after : Rel.optional base last y)
  | bulk (wait : Nat) (completion : graph.bulkAcquiringCompletion matching x wait)
      (source : graph.memoryProxy x .async)
      (target : graph.memoryProxy y .generic ∨ (graph.memoryProxy y .async ∧ graph.sameCTA x y))
      (path : graph.genericProxyLeg base wait y ax ay)
  | bulkGroup (waitId : Nat) (point : ProgramPoint) (wait : AsyncWait)
      (actual : graph.asyncWait? waitId=some (point,wait)) (family : wait.family=.bulkCopy)
      (completion : graph.groupCompletionOrder x waitId)
      (source : graph.bulkGroupSourceVisibleToGeneric x) (target : graph.memoryProxy y .generic)
      (path : graph.genericProxyLeg base waitId y ax ay)
  | copyBarrier (wait : Nat) (completion : graph.copyMBarrierAcquiringCompletion matching x wait)
      (source : graph.memoryProxy x .generic) (target : graph.memoryProxy y .generic)
      (path : graph.genericProxyLeg base wait y ax ay)
  | bulkWgmma (wait operation : Nat)
      (completion : graph.bulkAcquiringCompletion matching x wait)
      (reading : graph.wgmmaReadOf operation y) (source : graph.memoryProxy x .async)
      (path : (graph.sameCTA x y ∧ graph.genericProxyLeg base wait operation ax ay) ∨
        ∃ fence,graph.genericProxyLeg base wait fence ax ay ∧
          graph.DestinationProxyFenceAtAddress base ay fence y .async)
  | copyWgmma (wait operation fence : Nat)
      (completion : graph.copyMBarrierAcquiringCompletion matching x wait)
      (reading : graph.wgmmaReadOf operation y) (source : graph.memoryProxy x .generic)
      (path : graph.genericProxyLeg base wait fence ax ay)
      (destination : graph.DestinationProxyFenceAtAddress base ay fence y .async)
  | wgmmaGroup (operation waitId : Nat) (point : ProgramPoint) (wait : AsyncWait)
      (reading : graph.wgmmaReadOf operation x)
      (actual : graph.asyncWait? waitId=some (point,wait)) (family : wait.family=.wgmma)
      (full : wait.completion=.full) (completion : graph.groupCompletionOrder x waitId)
      (target : graph.memoryProxy y .generic) (path : graph.genericProxyLeg base waitId y ax ay)
  | descriptor (wait : Nat)
      (completion : graph.tmaDescriptorAcquiringCompletion matching x wait)
      (target : graph.memoryProxy y .generic) (path : graph.genericProxyLeg base wait y ax ay)

def OperationPreservedBase (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) : Prop :=
  ∃ ax ay,graph.OperationAccesses x ax ∧ graph.OperationAccesses y ay ∧
    AliasesBetween (graph.layoutAt x) (graph.layoutAt y) ax ay ∧
    graph.OperationPreservedRoute matching (graph.wgmmaAwareBaseCausality barriers matching) ax ay x y

/-- Observation may prefix one preserved route. There is no arbitrary
causality transitive closure and no issue-to-data visibility shortcut. -/
def OperationCausalitySpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) : Prop :=
  graph.OperationPreservedBase barriers matching x y ∨
    ∃ middle,graph.toByteGraph.Observation graph.po x middle ∧
      graph.OperationPreservedBase barriers matching middle y


/-- Comparison at one physical byte for an actual transitive base and
synchronization relation. Sequential API/cut edges are supplied by the
unified witness; they are not silently replaced by single-launch edges. -/
theorem preserved_for_base_sync_iff_operation_route
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (matching : MBarrierMatching) (base synchronization : Rel Nat)
    (transitive : Rel.Transitive base) (byte : PhysicalByte) (x y : Nat) :
    graph.wgmmaProxyPreservedForBaseAndSync matching base synchronization byte x y ↔
      ∃ ax ay,graph.accessesAddress x ax byte ∧ graph.accessesAddress y ay byte ∧
        graph.OperationPreservedRoute matching base ax ay x y synchronization := by
  constructor
  · intro preserved
    rcases preserved with ((bidirectional | directional) | api) |
      bulk | bulkGroup | copy | bulkWgmma | copyWgmma | wgmma | descriptor
    · obtain ⟨ax,ay,px,py,source,target,proxyX,proxyY,path⟩:=
        (graph.bidirectional_proxy_paths_iff base transitive byte x y).mp bidirectional
      exact ⟨ax,ay,source,target,.bidirectional px py proxyX proxyY
        ((graph.operation_proxy_path_iff valid wellFormed base byte ax ay px py x y source target).mp path)⟩
    · obtain ⟨ax,ay,release,acquire,source,target,proxyX,proxyY,fences,cta,before,communication,aliasPath,after⟩:=directional
      exact ⟨ax,ay,source,target,.directional release acquire proxyX proxyY fences cta before communication aliasPath after⟩
    · obtain ⟨ax,ay,px,py,first,last,source,target,proxyX,proxyY,notTensor,before,completion,after⟩:=api
      exact ⟨ax,ay,source,target,.api px py first last proxyX proxyY notTensor before completion after⟩
    · obtain ⟨wait,ax,ay,completion,source,target,proxyX,proxyY,path⟩:=bulk
      exact ⟨ax,ay,source,target,.bulk wait completion proxyX proxyY path⟩
    · obtain ⟨waitId,point,wait,ax,ay,actual,family,completion,source,target,proxyX,proxyY,path⟩:=bulkGroup
      exact ⟨ax,ay,source,target,.bulkGroup waitId point wait actual family completion proxyX proxyY path⟩
    · obtain ⟨wait,ax,ay,completion,source,target,proxyX,proxyY,path⟩:=copy
      exact ⟨ax,ay,source,target,.copyBarrier wait completion proxyX proxyY path⟩
    · obtain ⟨wait,operation,ax,ay,completion,reading,source,target,proxyX,path⟩:=bulkWgmma
      refine ⟨ax,ay,source,target,.bulkWgmma wait operation completion reading proxyX ?_⟩
      rcases path with localPath | ⟨fence,leg,bridge⟩
      · exact Or.inl localPath
      · exact Or.inr ⟨fence,leg,
          (graph.destinationProxyBridge_iff_address_guard valid wellFormed base byte fence y .async ay target).mp bridge⟩
    · obtain ⟨wait,operation,fence,ax,ay,completion,reading,source,target,proxyX,path,bridge⟩:=copyWgmma
      exact ⟨ax,ay,source,target,.copyWgmma wait operation fence completion reading proxyX path
        ((graph.destinationProxyBridge_iff_address_guard valid wellFormed base byte fence y .async ay target).mp bridge)⟩
    · obtain ⟨operation,waitId,point,wait,ax,ay,reading,actual,family,full,completion,source,target,proxyY,path⟩:=wgmma
      exact ⟨ax,ay,source,target,.wgmmaGroup operation waitId point wait reading actual family full completion proxyY path⟩
    · obtain ⟨wait,ax,ay,completion,source,target,proxyY,path⟩:=descriptor
      exact ⟨ax,ay,source,target,.descriptor wait completion proxyY path⟩
  · rintro ⟨ax,ay,sourceAccess,targetAccess,path⟩
    cases path with
    | bidirectional px py source target path=>
      exact Or.inl (Or.inl (Or.inl
        ((graph.bidirectional_proxy_paths_iff base transitive byte x y).mpr
          ⟨ax,ay,px,py,sourceAccess,targetAccess,source,target,
            (graph.operation_proxy_path_iff valid wellFormed base byte ax ay px py x y sourceAccess targetAccess).mpr path⟩)))
    | directional release acquire source target fences cta before communication aliasPath after=>
      exact Or.inl (Or.inl (Or.inr
        ⟨ax,ay,release,acquire,sourceAccess,targetAccess,source,target,fences,cta,before,communication,aliasPath,after⟩))
    | api px py first last source target notTensor before completion after=>
      exact Or.inl (Or.inr
        ⟨ax,ay,px,py,first,last,sourceAccess,targetAccess,source,target,notTensor,before,completion,after⟩)
    | bulk wait completion source target path=>
      exact Or.inr (Or.inl ⟨wait,ax,ay,completion,sourceAccess,targetAccess,source,target,path⟩)
    | bulkGroup waitId point wait actual family completion source target path=>
      exact Or.inr (Or.inr (Or.inl
        ⟨waitId,point,wait,ax,ay,actual,family,completion,sourceAccess,targetAccess,source,target,path⟩))
    | copyBarrier wait completion source target path=>
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨wait,ax,ay,completion,sourceAccess,targetAccess,source,target,path⟩)))
    | bulkWgmma wait operation completion reading source path=>
      have actualPath : (graph.sameCTA x y ∧ graph.genericProxyLeg base wait operation ax ay) ∨
          ∃ fence,graph.genericProxyLeg base wait fence ax ay ∧ graph.destinationProxyBridge base byte fence y .async := by
        rcases path with localPath | ⟨fence,leg,guard⟩
        · exact Or.inl localPath
        · exact Or.inr ⟨fence,leg,
            (graph.destinationProxyBridge_iff_address_guard valid wellFormed base byte fence y .async ay targetAccess).mpr guard⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨wait,operation,ax,ay,completion,reading,sourceAccess,targetAccess,source,actualPath⟩))))
    | copyWgmma wait operation fence completion reading source path guard=>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨wait,operation,fence,ax,ay,completion,reading,sourceAccess,targetAccess,source,path,
          (graph.destinationProxyBridge_iff_address_guard valid wellFormed base byte fence y .async ay targetAccess).mpr guard⟩)))))
    | wgmmaGroup operation waitId point wait reading actual family full completion target path=>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨operation,waitId,point,wait,ax,ay,reading,actual,family,full,completion,sourceAccess,targetAccess,target,path⟩))))))
    | descriptor wait completion target path=>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨wait,ax,ay,completion,sourceAccess,targetAccess,target,path⟩))))))

/-- Single-launch specialization retains the original public statement. -/
theorem preserved_iff_operation_route
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) :
    graph.wgmmaAwareProxyPreserved barriers matching byte x y ↔
      ∃ ax ay,graph.accessesAddress x ax byte ∧ graph.accessesAddress y ay byte ∧
        graph.OperationPreservedRoute matching (graph.wgmmaAwareBaseCausality barriers matching) ax ay x y := by
  exact graph.preserved_for_base_sync_iff_operation_route valid wellFormed matching
    (graph.wgmmaAwareBaseCausality barriers matching) graph.completionSW
    (by intro a b c first second; exact Rel.tc_trans first second) byte x y

theorem operation_preserved_base_projection_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    ByteGraph.ByteUnionCause (graph.wgmmaAwareProxyPreserved barriers matching) x y ↔
      graph.OperationPreservedBase barriers matching x y := by
  constructor
  · rintro ⟨byte,preserved⟩
    obtain ⟨ax,ay,source,target,path⟩:=
      (graph.preserved_iff_operation_route valid wellFormed barriers matching byte x y).mp preserved
    exact ⟨ax,ay,source.2,target.2,⟨byte,source.1,target.1⟩,path⟩
  · rintro ⟨ax,ay,source,target,⟨byte,mappedSource,mappedTarget⟩,path⟩
    exact ⟨byte,(graph.preserved_iff_operation_route valid wellFormed barriers matching byte x y).mpr
      ⟨ax,ay,⟨mappedSource,source⟩,⟨mappedTarget,target⟩,path⟩⟩

/-- Exact full-current-model operation-address correspondence,including
directional ranges,API and every completion branch plus Observation.
This theorem does not assert independent certification of all primitive
protocol definitions against the ISA,or mixed-size guard equivalence. -/
theorem operation_causality_projection_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    ByteGraph.ByteUnionCause (graph.wgmmaAwareCause barriers matching) x y ↔
      graph.OperationCausalitySpecification barriers matching x y := by
  constructor
  · rintro ⟨byte,preserved | ⟨middle,observation,preserved⟩⟩
    · exact Or.inl ((graph.operation_preserved_base_projection_iff valid wellFormed barriers matching x y).mp ⟨byte,preserved⟩)
    · exact Or.inr ⟨middle,observation,
        (graph.operation_preserved_base_projection_iff valid wellFormed barriers matching middle y).mp ⟨byte,preserved⟩⟩
  · rintro (preserved | ⟨middle,observation,preserved⟩)
    · obtain ⟨byte,ordered⟩:=(graph.operation_preserved_base_projection_iff valid wellFormed barriers matching x y).mpr preserved
      exact ⟨byte,Or.inl ordered⟩
    · obtain ⟨byte,ordered⟩:=(graph.operation_preserved_base_projection_iff valid wellFormed barriers matching middle y).mpr preserved
      exact ⟨byte,Or.inr ⟨middle,observation,ordered⟩⟩

#print axioms preserved_for_base_sync_iff_operation_route
#print axioms preserved_iff_operation_route
#print axioms operation_preserved_base_projection_iff
#print axioms operation_causality_projection_iff
end PTX.Model.ExecutionGraph
