import Common.PTX.MemoryModel.Relations.ProxyOrdering
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

theorem genericProxyLeg_base (g : ExecutionGraph Byte) (base : Rel Nat)
    (trans : Rel.Transitive base) (x y : Nat) (a b : ByteAddress)
    (leg : g.genericProxyLeg base x y a b) : base x y:=by
  rcases leg with ⟨_,path⟩ | ⟨fence,event,here,kind,first,last⟩
  · exact path
  · exact trans first last

theorem bidirectionalProxyPreservedBase_base (g : ExecutionGraph Byte) (base : Rel Nat)
    (trans : Rel.Transitive base) (byte : PhysicalByte) (x y : Nat)
    (preserved : g.bidirectionalProxyPreservedBase base byte x y) : base x y:=by
  obtain ⟨ax,ay,px,py,hx,hy,proxyX,proxyY,paths⟩:=preserved
  rcases paths with ⟨_,_,_,path⟩ | ⟨_,_,_,path⟩ | ⟨_,fence,bridge,leg⟩ |
    ⟨_,fence,bridge,leg⟩ | ⟨first,last,bridgeX,bridgeY,leg⟩
  · exact path
  · exact path
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,path⟩:=bridge
    exact trans path (g.genericProxyLeg_base base trans _ _ _ _ leg)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,path⟩:=bridge
    exact trans (g.genericProxyLeg_base base trans _ _ _ _ leg) path
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,pathX⟩:=bridgeX
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pathY⟩:=bridgeY
    exact trans pathX (trans (g.genericProxyLeg_base base trans _ _ _ _ leg) pathY)

/-- A derived base-path fact,not transitivity of byte causality. Directional
proxy communication is excluded only by an actual nongeneric source access. -/
theorem proxyPreservedBaseFor_base_of_not_generic (g : ExecutionGraph Byte) (base : Rel Nat)
    (trans : Rel.Transitive base) (completion : Rel.Subset g.completionSW base)
    (byte : PhysicalByte) (x y : Nat) (notGeneric : ¬g.memoryProxy x .generic)
    (preserved : g.proxyPreservedBaseFor base byte x y) : base x y:=by
  rcases preserved with (bidirectional | directional) | complete
  · exact g.bidirectionalProxyPreservedBase_base base trans byte x y bidirectional
  · obtain ⟨ax,ay,release,acquire,hx,hy,sourceGeneric,rest⟩:=directional
    exact False.elim (notGeneric sourceGeneric)
  · obtain ⟨ax,ay,px,py,first,last,hx,hy,proxyX,proxyY,notTensor,left,edge,right⟩:=complete
    have middle:=completion edge
    have beforeLast : base x last:=by
      rcases left with equal | path
      · simpa only [equal] using middle
      · exact trans path middle
    rcases right with equal | path
    · simpa only [equal] using beforeLast
    · exact trans beforeLast path
#print axioms genericProxyLeg_base
#print axioms bidirectionalProxyPreservedBase_base
#print axioms proxyPreservedBaseFor_base_of_not_generic
end PTX.Model.ExecutionGraph
