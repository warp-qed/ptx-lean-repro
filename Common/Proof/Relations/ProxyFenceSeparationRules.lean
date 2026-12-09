import Common.Proof.Correspondence.TensormapFenceGuardSpecification

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- Decode the actual program-origin fence record without inventing an
event or changing its position in the execution graph. -/
theorem proxyFence_event (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (fence : ProxyFence)
    (selected : g.proxyFence? id=some (point,fence)) :
    g.event? id=some ⟨.program point,.proxyFence fence⟩ := by
  cases actual : g.event? id with
  | none=>simp [proxyFence?,actual] at selected
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all [proxyFence?]

/-- A proxy fence is not an ordinary release-pattern anchor. In particular
a tensormap release does not publish arbitrary generic data as an ordinary
memory fence would. Other independent synchronization remains available. -/
theorem proxy_fence_not_ordinary_release (g : ExecutionGraph Byte)
    (id write : Nat) (point : ProgramPoint) (fence : ProxyFence)
    (actual : g.event? id=some ⟨.program point,.proxyFence fence⟩) :
    ¬g.ordinaryReleasePattern id write := by
  intro pattern
  rcases pattern with ⟨_,_,event,found,release⟩ |
    ⟨_,_,⟨event,found,ordinary⟩ | ⟨_,event,op,access,found,_,_,release⟩⟩
  · have same:=Option.some.inj (found.symm.trans actual)
    subst event
    cases release
  · have same:=Option.some.inj (found.symm.trans actual)
    subst event
    simp [Event.releaseFence] at ordinary
  · have same:=Option.some.inj (found.symm.trans actual)
    subst event
    cases release

theorem proxy_fence_not_ordinary_acquire (g : ExecutionGraph Byte)
    (read id : Nat) (point : ProgramPoint) (fence : ProxyFence)
    (actual : g.event? id=some ⟨.program point,.proxyFence fence⟩) :
    ¬g.ordinaryAcquirePattern read id := by
  intro pattern
  rcases pattern with ⟨_,_,event,found,acquire⟩ |
    ⟨_,_,⟨event,found,ordinary⟩ | ⟨_,event,op,access,found,_,_,acquire⟩⟩
  · have same:=Option.some.inj (found.symm.trans actual)
    subst event
    cases acquire
  · have same:=Option.some.inj (found.symm.trans actual)
    subst event
    simp [Event.acquireFence] at ordinary
  · have same:=Option.some.inj (found.symm.trans actual)
    subst event
    cases acquire

/-- A concrete successful common proxy-fence step cannot itself anchor
ordinary acquire/release SW on either side. Proxy-specific relay paths
remain in their existing separate relation, not the ordinary BC closure. -/
theorem evalProxyFence_no_ordinary_sw_anchor (g : ExecutionGraph SymbolicByte)
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : ProxyFenceInstruction)
    (before after : List (Event SymbolicByte))
    (success : s.evalProxyFence geometry thread environment spec=.ok next)
    (context : g.events=before++next.events++after) :
    let id:=before.length+s.events.length
    ∀ other,¬g.acquireReleaseSW id other ∧ ¬g.acquireReleaseSW other id := by
  obtain ⟨record,_,selected⟩ :=
    evalProxyFence_event_in_context g s next geometry thread environment spec before after success context
  have actual:=g.proxyFence_event _ _ _ selected
  dsimp only
  intro other
  constructor
  · rintro ⟨write,read,release,_,_,_⟩
    exact g.proxy_fence_not_ordinary_release _ write _ record actual release
  · rintro ⟨write,read,_,acquire,_,_⟩
    exact g.proxy_fence_not_ordinary_acquire read _ _ record actual acquire

#print axioms proxyFence_event
#print axioms proxy_fence_not_ordinary_release
#print axioms proxy_fence_not_ordinary_acquire
#print axioms evalProxyFence_no_ordinary_sw_anchor
end PTX.Model.ExecutionGraph
