import Common.PTX.MemoryModel.Relations.ProxyOrdering
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u} (g : ExecutionGraph Byte) (base : Rel Nat)
    (forward : ∀ x y,base x y → x<y)
include forward

/-- A strict index measure for an already proved alias-aware leg. This is
one-way proof evidence; it neither creates a causality edge nor adds an axiom. -/
theorem generic_proxy_leg_lt (x y : Nat) (ax ay : ByteAddress)
    (leg : g.genericProxyLeg base x y ax ay) : x<y := by
  rcases leg with ⟨_,edge⟩ | ⟨fence,event,_,_,left,right⟩
  · exact forward x y edge
  · exact Nat.lt_trans (forward x fence left) (forward fence y right)

theorem source_proxy_bridge_lt (byte : PhysicalByte) (x fence : Nat) (proxy : Proxy)
    (bridge : g.sourceProxyBridge base byte x fence proxy) : x<fence := by
  obtain ⟨event,record,source,_,_,_,_,_,_,_,edge⟩:=bridge
  exact forward x fence edge

theorem destination_proxy_bridge_lt (byte : PhysicalByte) (fence y : Nat) (proxy : Proxy)
    (bridge : g.destinationProxyBridge base byte fence y proxy) : fence<y := by
  obtain ⟨event,record,destination,_,_,_,_,_,_,_,edge⟩:=bridge
  exact forward fence y edge

theorem bidirectional_proxy_lt (byte : PhysicalByte) (x y : Nat)
    (visible : g.bidirectionalProxyPreservedBase base byte x y) : x<y := by
  obtain ⟨ax,ay,px,py,_,_,_,_,path⟩:=visible
  rcases path with ⟨_,_,_,edge⟩ | ⟨_,_,_,edge⟩ | ⟨_,fence,bridge,leg⟩ |
    ⟨_,fence,bridge,leg⟩ | ⟨first,last,left,right,leg⟩
  · exact forward x y edge
  · exact forward x y edge
  · exact Nat.lt_trans (g.source_proxy_bridge_lt base forward byte x fence px bridge)
      (g.generic_proxy_leg_lt base forward fence y ax ay leg)
  · exact Nat.lt_trans (g.generic_proxy_leg_lt base forward x fence ax ay leg)
      (g.destination_proxy_bridge_lt base forward byte fence y py bridge)
  · exact Nat.lt_trans (g.source_proxy_bridge_lt base forward byte x first px left)
      (Nat.lt_trans (g.generic_proxy_leg_lt base forward first last ax ay leg)
        (g.destination_proxy_bridge_lt base forward byte last y py right))

theorem directional_communication_lt
    (poForward : ∀ x y,g.po x y → x<y)
    (observationForward : ∀ x y,g.toByteGraph.Observation g.po x y → x<y)
    (release acquire : Nat) (communication : g.directionalProxyCommunication base release acquire) :
    release<acquire := by
  rcases communication with edge | ⟨write,read,_,_,_,_,before,after,observed⟩
  · exact forward release acquire edge
  · exact Nat.lt_trans (poForward release write before)
      (Nat.lt_trans (observationForward write read observed) (poForward read acquire after))

theorem explicit_proxy_lt
    (poForward : ∀ x y,g.po x y → x<y)
    (observationForward : ∀ x y,g.toByteGraph.Observation g.po x y → x<y)
    (byte : PhysicalByte) (x y : Nat)
    (visible : g.explicitProxyPreservedBase base byte x y) : x<y := by
  rcases visible with bidirectional | directional
  · exact g.bidirectional_proxy_lt base forward byte x y bidirectional
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,_,_,before,communicated,_,after⟩:=directional
    exact Nat.lt_trans (forward x release before)
      (Nat.lt_trans (g.directional_communication_lt base forward poForward observationForward
        release acquire communicated) (forward acquire y after))

theorem synchronization_proxy_lt (sync : Rel Nat)
    (syncForward : ∀ x y,sync x y → x<y) (byte : PhysicalByte) (x y : Nat)
    (visible : g.synchronizationProxyPreservedBase base sync byte x y) : x<y := by
  obtain ⟨ax,ay,px,py,first,last,_,_,_,_,_,before,synchronized,after⟩:=visible
  have left : x≤first:=by
    rcases before with equal | edge
    · omega
    · exact Nat.le_of_lt (forward x first edge)
  have right : last≤y:=by
    rcases after with equal | edge
    · omega
    · exact Nat.le_of_lt (forward last y edge)
  have middle:=syncForward first last synchronized
  omega

#print axioms explicit_proxy_lt
#print axioms synchronization_proxy_lt
end PTX.Model.ExecutionGraph
