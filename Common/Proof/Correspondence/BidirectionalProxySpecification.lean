import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- Relational presentation of the nine bidirectional proxy/alias paths
in NVlabs/mixedproxy, alloy/ptx.als, pinned at
0807da29ac98d86a44179a65d430b78532e662b5, lines182–204.
The endpoint-byte and actual fence guards are those of this implementation;
this presentation does not independently certify those guards, directional
tensormap fences, implicit completion rules or PTX/hardware soundness. -/
inductive BidirectionalProxyPath (g : ExecutionGraph Byte) (base : Rel Nat)
    (byte : PhysicalByte) (ax ay : ByteAddress) (px py : Proxy) (x y : Nat) : Prop where
  | generic (address : ax=ay) (source : px=.generic) (destination : py=.generic)
      (ordered : base x y)
  | sameBlock (address : ax=ay) (proxy : px=py) (block : g.sameCTA x y)
      (ordered : base x y)
  | source (address : ax=ay) (destination : py=.generic) (fence : Nat)
      (switch : g.sourceProxyBridge base byte x fence px) (after : base fence y)
  | destination (address : ax=ay) (source : px=.generic) (fence : Nat)
      (before : base x fence) (switch : g.destinationProxyBridge base byte fence y py)
  | both (address : ax=ay) (first last : Nat)
      (source : g.sourceProxyBridge base byte x first px) (between : base first last)
      (destination : g.destinationProxyBridge base byte last y py)
  | aliasGeneric (source : px=.generic) (destination : py=.generic)
      (fence : Nat) (event : Event Byte)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base x fence) (after : base fence y)
  | aliasSource (destination : py=.generic) (first fence : Nat) (event : Event Byte)
      (source : g.sourceProxyBridge base byte x first px)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base first fence) (after : base fence y)
  | aliasDestination (source : px=.generic) (fence last : Nat) (event : Event Byte)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base x fence) (after : base fence last)
      (destination : g.destinationProxyBridge base byte last y py)
  | aliasBoth (first fence last : Nat) (event : Event Byte)
      (source : g.sourceProxyBridge base byte x first px)
      (here : g.event? fence=some event) (isAlias : event.kind=.aliasFence)
      (before : base first fence) (after : base fence last)
      (destination : g.destinationProxyBridge base byte last y py)

def BidirectionalProxyPathSpecification (g : ExecutionGraph Byte) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) : Prop :=
  ∃ ax ay px py, g.accessesAddress x ax byte ∧ g.accessesAddress y ay byte ∧
    g.memoryProxy x px ∧ g.memoryProxy y py ∧
    g.BidirectionalProxyPath base byte ax ay px py x y

/-- Factoring the generic leg retains every ordered proxy/alias placement.
Transitivity is required only to reconstruct the redundant endpoint base
premise of the generic alias case. No transitivity of byte cause is assumed. -/
theorem bidirectional_proxy_paths_iff (g : ExecutionGraph Byte) (base : Rel Nat)
    (transitive : Rel.Transitive base) (byte : PhysicalByte) (x y : Nat) :
    g.bidirectionalProxyPreservedBase base byte x y ↔
      g.BidirectionalProxyPathSpecification base byte x y := by
  constructor
  · rintro ⟨ax,ay,px,py,hx,hy,hpx,hpy,paths⟩
    refine ⟨ax,ay,px,py,hx,hy,hpx,hpy,?_⟩
    rcases paths with generic | block | source | destination | both
    · obtain ⟨leg,hpx,hpy,ordered⟩:=generic
      rcases leg with ⟨address,_⟩ | ⟨fence,event,here,isAlias,before,after⟩
      · exact .generic address hpx hpy ordered
      · exact .aliasGeneric hpx hpy fence event here isAlias before after
    · exact .sameBlock block.1 block.2.1 block.2.2.1 block.2.2.2
    · obtain ⟨hpy,fence,switch,leg⟩:=source
      rcases leg with ⟨address,after⟩ | ⟨aliasFence,event,here,isAlias,before,after⟩
      · exact .source address hpy fence switch after
      · exact .aliasSource hpy fence aliasFence event switch here isAlias before after
    · obtain ⟨hpx,fence,switch,leg⟩:=destination
      rcases leg with ⟨address,before⟩ | ⟨aliasFence,event,here,isAlias,before,after⟩
      · exact .destination address hpx fence before switch
      · exact .aliasDestination hpx aliasFence fence event here isAlias before after switch
    · obtain ⟨first,last,source,destination,leg⟩:=both
      rcases leg with ⟨address,between⟩ | ⟨fence,event,here,isAlias,before,after⟩
      · exact .both address first last source between destination
      · exact .aliasBoth first fence last event source here isAlias before after destination
  · rintro ⟨ax,ay,px,py,hx,hy,hpx,hpy,path⟩
    refine ⟨ax,ay,px,py,hx,hy,hpx,hpy,?_⟩
    cases path with
    | generic address source destination ordered =>
      exact Or.inl ⟨Or.inl ⟨address,ordered⟩,source,destination,ordered⟩
    | sameBlock address proxy block ordered =>
      exact Or.inr (Or.inl ⟨address,proxy,block,ordered⟩)
    | source address destination fence switch after =>
      exact Or.inr (Or.inr (Or.inl ⟨destination,fence,switch,Or.inl ⟨address,after⟩⟩))
    | destination address source fence before switch =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨source,fence,switch,Or.inl ⟨address,before⟩⟩)))
    | both address first last source between destination =>
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨first,last,source,destination,Or.inl ⟨address,between⟩⟩)))
    | aliasGeneric source destination fence event here isAlias before after =>
      exact Or.inl ⟨Or.inr ⟨fence,event,here,isAlias,before,after⟩,
        source,destination,transitive before after⟩
    | aliasSource destination first fence event source here isAlias before after =>
      exact Or.inr (Or.inr (Or.inl
        ⟨destination,first,source,Or.inr ⟨fence,event,here,isAlias,before,after⟩⟩))
    | aliasDestination source fence last event here isAlias before after destination =>
      exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨source,last,destination,Or.inr ⟨fence,event,here,isAlias,before,after⟩⟩)))
    | aliasBoth first fence last event source here isAlias before after destination =>
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨first,last,source,destination,Or.inr ⟨fence,event,here,isAlias,before,after⟩⟩)))

/-- The correspondence uses the actual base shared by ordinary, copy,
mbarrier and WGMMA ordering. It covers the explicit bidirectional component,
not the whole integrated cause relation. -/
theorem integrated_bidirectional_proxy_paths_iff (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) :
    g.bidirectionalProxyPreservedBase (g.wgmmaAwareBaseCausality barriers mbarriers) byte x y ↔
      g.BidirectionalProxyPathSpecification (g.wgmmaAwareBaseCausality barriers mbarriers) byte x y :=
  g.bidirectional_proxy_paths_iff _ (by
    intro a b c first second
    exact Rel.tc_trans first second) byte x y

#print axioms bidirectional_proxy_paths_iff
#print axioms integrated_bidirectional_proxy_paths_iff
end PTX.Model.ExecutionGraph
