import Common.Proof.Correspondence.ActualRaceCoherenceCorrespondence
import Common.Proof.Correspondence.BidirectionalProxySpecification

namespace PTX.Model.ExecutionGraph

/-- Primitive virtual operation access,without a physical-byte index. -/
def OperationAccesses (graph : ExecutionGraph SymbolicByte) (id : Nat) (address : ByteAddress) : Prop :=
  ∃ operation access,graph.memory? id=some operation ∧
    (operation.read=some access ∨ operation.write=some access) ∧ access.footprint.contains address

/-- A source-side explicit fence path stated at the operation's actual virtual
address. This definition does not invoke byte cause or sourceProxyBridge. -/
def SourceProxyFenceAtAddress (graph : ExecutionGraph SymbolicByte) (base : Rel Nat)
    (address : ByteAddress) (x fenceId : Nat) (proxy : Proxy) : Prop :=
  ∃ event fence source,graph.event? fenceId=some event ∧ event.kind=.proxyFence fence ∧
    graph.event? x=some source ∧ fence.mode=.bidirectional ∧ fence.permits proxy .generic ∧
    graph.sameCTA x fenceId ∧ fence.coversAddress address ∧ base x fenceId

def DestinationProxyFenceAtAddress (graph : ExecutionGraph SymbolicByte) (base : Rel Nat)
    (address : ByteAddress) (fenceId y : Nat) (proxy : Proxy) : Prop :=
  ∃ event fence destination,graph.event? fenceId=some event ∧ event.kind=.proxyFence fence ∧
    graph.event? y=some destination ∧ fence.mode=.bidirectional ∧ fence.permits .generic proxy ∧
    graph.sameCTA fenceId y ∧ fence.coversAddress address ∧ base fenceId y

theorem sourceProxyBridge_iff_address_guard
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (byte : PhysicalByte) (x fenceId : Nat) (proxy : Proxy)
    (address : ByteAddress) (accessed : graph.accessesAddress x address byte) :
    graph.sourceProxyBridge base byte x fenceId proxy ↔
      graph.SourceProxyFenceAtAddress base address x fenceId proxy := by
  constructor
  · rintro ⟨event,record,source,found,kind,sourceFound,mode,permits,cta,covered,ordered⟩
    obtain ⟨point,origin,supported⟩:=valid event record (List.mem_of_getElem? found)
      (by simp [Event.rawProxyFence?,kind])
    rw [ProxyFence.supportedFor,mode] at supported
    obtain ⟨oldAddress,oldAccess,oldCover⟩:=covered
    have cover:=record.covers_of_same_space_no_range oldAddress address supported.2.2.2.1
      (graph.accessesAddress_same_space wellFormed x oldAddress address byte byte oldAccess accessed) oldCover
    exact ⟨event,record,source,found,kind,sourceFound,mode,permits,cta,cover,ordered⟩
  · rintro ⟨event,record,source,found,kind,sourceFound,mode,permits,cta,covered,ordered⟩
    exact ⟨event,record,source,found,kind,sourceFound,mode,permits,cta,
      ⟨address,accessed,covered⟩,ordered⟩

theorem destinationProxyBridge_iff_address_guard
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (byte : PhysicalByte) (fenceId y : Nat) (proxy : Proxy)
    (address : ByteAddress) (accessed : graph.accessesAddress y address byte) :
    graph.destinationProxyBridge base byte fenceId y proxy ↔
      graph.DestinationProxyFenceAtAddress base address fenceId y proxy := by
  constructor
  · rintro ⟨event,record,destination,found,kind,destinationFound,mode,permits,cta,covered,ordered⟩
    obtain ⟨point,origin,supported⟩:=valid event record (List.mem_of_getElem? found)
      (by simp [Event.rawProxyFence?,kind])
    rw [ProxyFence.supportedFor,mode] at supported
    obtain ⟨oldAddress,oldAccess,oldCover⟩:=covered
    have cover:=record.covers_of_same_space_no_range oldAddress address supported.2.2.2.1
      (graph.accessesAddress_same_space wellFormed y oldAddress address byte byte oldAccess accessed) oldCover
    exact ⟨event,record,destination,found,kind,destinationFound,mode,permits,cta,cover,ordered⟩
  · rintro ⟨event,record,destination,found,kind,destinationFound,mode,permits,cta,covered,ordered⟩
    exact ⟨event,record,destination,found,kind,destinationFound,mode,permits,cta,
      ⟨address,accessed,covered⟩,ordered⟩

inductive OperationProxyPath (g : ExecutionGraph SymbolicByte) (base : Rel Nat)
    (ax ay : ByteAddress) (px py : Proxy) (x y : Nat) : Prop where
  | generic (address : ax=ay) (source : px=.generic) (destination : py=.generic)
      (ordered : base x y)
  | sameBlock (address : ax=ay) (proxy : px=py) (block : g.sameCTA x y)
      (ordered : base x y)
  | source (address : ax=ay) (destination : py=.generic) (fence : Nat)
      (switch : g.SourceProxyFenceAtAddress base ax x fence px) (after : base fence y)
  | destination (address : ax=ay) (source : px=.generic) (fence : Nat)
      (before : base x fence) (switch : g.DestinationProxyFenceAtAddress base ay fence y py)
  | both (address : ax=ay) (first last : Nat)
      (source : g.SourceProxyFenceAtAddress base ax x first px) (between : base first last)
      (destination : g.DestinationProxyFenceAtAddress base ay last y py)
  | aliasGeneric (source : px=.generic) (destination : py=.generic)
      (fence : Nat) (event : Event SymbolicByte)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base x fence) (after : base fence y)
  | aliasSource (destination : py=.generic) (first fence : Nat) (event : Event SymbolicByte)
      (source : g.SourceProxyFenceAtAddress base ax x first px)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base first fence) (after : base fence y)
  | aliasDestination (source : px=.generic) (fence last : Nat) (event : Event SymbolicByte)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base x fence) (after : base fence last)
      (destination : g.DestinationProxyFenceAtAddress base ay last y py)
  | aliasBoth (first fence last : Nat) (event : Event SymbolicByte)
      (source : g.SourceProxyFenceAtAddress base ax x first px)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base first fence) (after : base fence last)
      (destination : g.DestinationProxyFenceAtAddress base ay last y py)


/-- No byte-indexed cause relation occurs in this operation-address
specification. Virtual aliases still require a shared physical location. -/
def OperationBidirectionalBase (graph : ExecutionGraph SymbolicByte) (base : Rel Nat)
    (x y : Nat) : Prop :=
  ∃ ax ay px py,graph.OperationAccesses x ax ∧ graph.OperationAccesses y ay ∧
    AliasesBetween (graph.layoutAt x) (graph.layoutAt y) ax ay ∧ graph.memoryProxy x px ∧ graph.memoryProxy y py ∧
    graph.OperationProxyPath base ax ay px py x y

theorem operation_proxy_path_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (byte : PhysicalByte) (ax ay : ByteAddress) (px py : Proxy) (x y : Nat)
    (sourceAccess : graph.accessesAddress x ax byte) (targetAccess : graph.accessesAddress y ay byte) :
    graph.BidirectionalProxyPath base byte ax ay px py x y ↔
      graph.OperationProxyPath base ax ay px py x y := by
  have sourceGuard (fence : Nat) := graph.sourceProxyBridge_iff_address_guard
    valid wellFormed base byte x fence px ax sourceAccess
  have targetGuard (fence : Nat) := graph.destinationProxyBridge_iff_address_guard
    valid wellFormed base byte fence y py ay targetAccess
  constructor
  · intro path
    cases path with
    | generic address source destination ordered =>
      exact .generic address source destination ordered
    | sameBlock address proxy block ordered =>
      exact .sameBlock address proxy block ordered
    | source address destination fence switch after =>
      exact .source address destination fence ((sourceGuard fence).mp switch) after
    | destination address source fence before switch =>
      exact .destination address source fence before ((targetGuard fence).mp switch)
    | both address first last source between destination =>
      exact .both address first last ((sourceGuard first).mp source) between ((targetGuard last).mp destination)
    | aliasGeneric source destination fence event here isAlias before after =>
      exact .aliasGeneric source destination fence event here isAlias before after
    | aliasSource destination first fence event source here isAlias before after =>
      exact .aliasSource destination first fence event ((sourceGuard first).mp source) here isAlias before after
    | aliasDestination source fence last event here isAlias before after destination =>
      exact .aliasDestination source fence last event here isAlias before after ((targetGuard last).mp destination)
    | aliasBoth first fence last event source here isAlias before after destination =>
      exact .aliasBoth first fence last event ((sourceGuard first).mp source) here isAlias before after ((targetGuard last).mp destination)
  · intro path
    cases path with
    | generic address source destination ordered =>
      exact .generic address source destination ordered
    | sameBlock address proxy block ordered =>
      exact .sameBlock address proxy block ordered
    | source address destination fence switch after =>
      exact .source address destination fence ((sourceGuard fence).mpr switch) after
    | destination address source fence before switch =>
      exact .destination address source fence before ((targetGuard fence).mpr switch)
    | both address first last source between destination =>
      exact .both address first last ((sourceGuard first).mpr source) between ((targetGuard last).mpr destination)
    | aliasGeneric source destination fence event here isAlias before after =>
      exact .aliasGeneric source destination fence event here isAlias before after
    | aliasSource destination first fence event source here isAlias before after =>
      exact .aliasSource destination first fence event ((sourceGuard first).mpr source) here isAlias before after
    | aliasDestination source fence last event here isAlias before after destination =>
      exact .aliasDestination source fence last event here isAlias before after ((targetGuard last).mpr destination)
    | aliasBoth first fence last event source here isAlias before after destination =>
      exact .aliasBoth first fence last event ((sourceGuard first).mpr source) here isAlias before after ((targetGuard last).mpr destination)

theorem bidirectional_operation_projection_iff
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (base : Rel Nat) (transitive : Rel.Transitive base) (x y : Nat) :
    ByteGraph.ByteUnionCause (graph.bidirectionalProxyPreservedBase base) x y ↔
      graph.OperationBidirectionalBase base x y := by
  constructor
  · rintro ⟨byte,preserved⟩
    obtain ⟨ax,ay,px,py,source,target,proxyX,proxyY,path⟩:=
      (graph.bidirectional_proxy_paths_iff base transitive byte x y).mp preserved
    exact ⟨ax,ay,px,py,source.2,target.2,⟨byte,source.1,target.1⟩,proxyX,proxyY,
      (graph.operation_proxy_path_iff valid wellFormed base byte ax ay px py x y source target).mp path⟩
  · rintro ⟨ax,ay,px,py,source,target,⟨byte,mappedSource,mappedTarget⟩,proxyX,proxyY,path⟩
    have sourceAccess : graph.accessesAddress x ax byte:=⟨mappedSource,source⟩
    have targetAccess : graph.accessesAddress y ay byte:=⟨mappedTarget,target⟩
    refine ⟨byte,(graph.bidirectional_proxy_paths_iff base transitive byte x y).mpr ?_⟩
    exact ⟨ax,ay,px,py,sourceAccess,targetAccess,proxyX,proxyY,
      (graph.operation_proxy_path_iff valid wellFormed base byte ax ay px py x y sourceAccess targetAccess).mpr path⟩

#print axioms sourceProxyBridge_iff_address_guard
#print axioms destinationProxyBridge_iff_address_guard
#print axioms operation_proxy_path_iff
#print axioms bidirectional_operation_projection_iff
end PTX.Model.ExecutionGraph
