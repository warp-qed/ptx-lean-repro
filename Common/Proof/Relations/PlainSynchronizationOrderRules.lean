import Common.Proof.Execution.State.PlainEventRules

namespace PTX.Model.ExecutionGraph
set_option autoImplicit false

/-- Strict order for the original proxy formula with its actual supplied
synchronization relation. No instruction-specific alternative is removed
without deriving its absence from the actual event records. -/
theorem PlainEvents.proxy_sync_forward (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (matching : MBarrierMatching)
    (base synchronization : Rel Nat)
    (baseForward : ∀ x y,base x y → x<y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (syncForward : ∀ x y,synchronization x y → x<y)
    (byte : PhysicalByte) (x y : Nat)
    (edge : g.wgmmaProxyPreservedForBaseAndSync matching base synchronization byte x y) : x<y := by
  rcases edge with (explicit | synchronized) | bulk | group | copy | bulkWg | copyWg | wg | descriptor
  · exact PlainEvents.proxy_base_forward g plain base baseForward completionForward byte x y (Or.inl explicit)
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,before,edge,after⟩:=synchronized
    have left : x≤first := by
      rcases before with equal | edge
      · omega
      · exact Nat.le_of_lt (baseForward x first edge)
    have right : finish≤y := by
      rcases after with equal | edge
      · omega
      · exact Nat.le_of_lt (baseForward finish y edge)
    have middle:=syncForward first finish edge
    omega
  · obtain ⟨wait,_,_,acquiring,_⟩:=bulk
    obtain ⟨_,record,_,_,_,_,found,_⟩:=acquiring
    rw [PlainEvents.no_mbarrier g plain wait] at found
    cases found
  · obtain ⟨wait,_,_,_,_,found,_⟩:=group
    rw [PlainEvents.no_asyncWait g plain wait] at found
    cases found
  · obtain ⟨wait,_,_,acquiring,_⟩:=copy
    obtain ⟨_,_,_,record,_,_,_,_,found,_⟩:=acquiring
    rw [PlainEvents.no_mbarrier g plain wait] at found
    cases found
  · obtain ⟨wait,_,_,_,acquiring,_⟩:=bulkWg
    obtain ⟨_,record,_,_,_,_,found,_⟩:=acquiring
    rw [PlainEvents.no_mbarrier g plain wait] at found
    cases found
  · obtain ⟨wait,_,_,_,_,acquiring,_⟩:=copyWg
    obtain ⟨_,_,_,record,_,_,_,_,found,_⟩:=acquiring
    rw [PlainEvents.no_mbarrier g plain wait] at found
    cases found
  · obtain ⟨_,wait,_,_,_,_,_,found,_⟩:=wg
    rw [PlainEvents.no_asyncWait g plain wait] at found
    cases found
  · obtain ⟨wait,_,_,acquiring,_⟩:=descriptor
    obtain ⟨_,record,_,_,_,found,_⟩:=acquiring
    rw [PlainEvents.no_mbarrier g plain wait] at found
    cases found

theorem PlainEvents.cause_sync_forward (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (matching : MBarrierMatching)
    (base synchronization : Rel Nat)
    (baseForward : ∀ x y,base x y → x<y)
    (completionForward : ∀ x y,g.completionSW x y → x<y)
    (syncForward : ∀ x y,synchronization x y → x<y)
    (rfForward : ∀ byte x y,g.rf byte (.event x) y → x<y)
    (byte : PhysicalByte) (x y : Nat)
    (edge : g.wgmmaCauseForBaseAndSync matching base synchronization byte x y) : x<y := by
  rcases edge with proxy | ⟨middle,observed,proxy⟩
  · exact PlainEvents.proxy_sync_forward g plain matching base synchronization
      baseForward completionForward syncForward byte x y proxy
  · exact Nat.lt_trans (observation_forward_of_rf_forward g rfForward x middle observed)
      (PlainEvents.proxy_sync_forward g plain matching base synchronization
        baseForward completionForward syncForward byte middle y proxy)

#print axioms PlainEvents.proxy_sync_forward
#print axioms PlainEvents.cause_sync_forward
end PTX.Model.ExecutionGraph
