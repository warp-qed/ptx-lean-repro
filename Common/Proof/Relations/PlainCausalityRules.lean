import Common.Proof.Execution.State.PlainEventRules

namespace PTX.Model.ExecutionGraph

variable (g : ExecutionGraph SymbolicByte) (plain : g.PlainEvents)
include plain

/-- With no collective, async, release or SC events, the complete copy-order
relation still retains precisely API completion. Absence is proved from
actual events rather than replacing the common runtime semantics. -/
theorem PlainEvents.copy_order_is_completion
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat) :
    g.copyAwareOrder barriers mbarriers x y ↔ g.completionSW x y := by
  constructor
  · intro h
    rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
    · exact PlainEvents.ordinary_sw_completion g plain noRelease noSC barriers x y hordinary
    · obtain ⟨write,read,hr,_⟩:=hrelease
      rcases hr with hr | hr
      · exact False.elim (PlainEvents.no_release_pattern g plain noRelease x write hr)
      · exact False.elim (PlainEvents.no_async_release g plain x write hr)
    · obtain ⟨object,ai,wi,ar,wr,wait,state,_,_,_,hr,_⟩:=hmbarrier
      rw [PlainEvents.no_mbarrier g plain] at hr
      cases hr
    · exact False.elim (PlainEvents.no_async_effect g plain x y hissue.1)
    · obtain ⟨issue,point,record,readOp,writeOp,hi,_⟩:=hcopy
      rw [PlainEvents.no_asyncIssue g plain] at hi
      cases hi
    · obtain ⟨issue,point,record,operation,_,_,hw,_⟩:=hgroup
      rw [PlainEvents.no_asyncWait g plain] at hw
      cases hw
  · intro h
    exact Or.inl (Or.inr (Or.inr (Or.inr h)))

/-- A chosen transitive relation bounds the actual integrated base whenever
it contains program order and API completion. The conclusion concerns base
causality; it does not assert that final byte causality is transitive. -/
theorem PlainEvents.base_into
    (noRelease : ∀ id event,g.event? id=some event → event.hasRelease=false)
    (noSC : ∀ x y,¬g.sc x y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (R : Rel Nat) (transitive : Rel.Transitive R)
    (po : Rel.Subset g.po R) (completion : Rel.Subset g.completionSW R) :
    Rel.Subset (g.wgmmaAwareBaseCausality barriers mbarriers) R := by
  have copy : Rel.Subset (g.copyAwareBaseCausality barriers mbarriers) R := by
    intro x y h
    apply Rel.tc_of_transitive transitive
    apply Rel.tc_mono (s:=R) _ h
    intro x y h
    rcases h with hp | hc
    · exact po hp
    · exact completion
        ((PlainEvents.copy_order_is_completion g plain noRelease noSC barriers mbarriers x y).mp hc)
  intro x y h
  apply Rel.tc_of_transitive transitive
  apply Rel.tc_mono (s:=R) _ h
  intro x y h
  rcases h with hc | hf
  · exact copy hc
  · exact False.elim (PlainEvents.no_wgmma_proxy_order g plain _ _ hf)

/-- Every surviving plain-event proxy path is bounded by the supplied
transitive order. Explicit fences are ruled out by their actual absence;
API synchronization paths and their before/after base paths remain. -/
theorem PlainEvents.proxy_base_into (base R : Rel Nat)
    (transitive : Rel.Transitive R) (bounded : Rel.Subset base R)
    (completion : Rel.Subset g.completionSW R)
    (byte : PhysicalByte) (x y : Nat)
    (h : g.proxyPreservedBaseFor base byte x y) : R x y := by
  rcases h with (hb | hd) | hc
  · obtain ⟨ax,ay,px,py,_,_,_,_,hp⟩:=hb
    rcases hp with ⟨_,_,_,hb⟩ | ⟨_,_,_,hb⟩ | ⟨_,fence,hbridge,_⟩ |
      ⟨_,fence,hbridge,_⟩ | ⟨fence,last,hbridge,_⟩
    · exact bounded hb
    · exact bounded hb
    · obtain ⟨event,record,source,he,hkind,_⟩:=hbridge
      exact False.elim (PlainEvents.no_proxy_kind g plain fence event record he hkind)
    · obtain ⟨event,record,destination,he,hkind,_⟩:=hbridge
      exact False.elim (PlainEvents.no_proxy_kind g plain fence event record he hkind)
    · obtain ⟨event,record,source,he,hkind,_⟩:=hbridge
      exact False.elim (PlainEvents.no_proxy_kind g plain fence event record he hkind)
  · obtain ⟨ax,ay,release,acquire,_,_,_,_,hf,_⟩:=hd
    obtain ⟨rp,ap,rFence,aFence,hr,_⟩:=hf
    rw [PlainEvents.no_proxyFence g plain] at hr
    cases hr
  · obtain ⟨ax,ay,px,py,first,finish,_,_,_,_,_,hbefore,hcomp,hafter⟩:=hc
    have middle:=completion hcomp
    have left : R x finish := by
      rcases hbefore with h | h
      · subst first;exact middle
      · exact transitive (bounded h) middle
    rcases hafter with h | h
    · subst finish;exact left
    · exact transitive left (bounded h)

#print axioms PlainEvents.copy_order_is_completion
#print axioms PlainEvents.base_into
#print axioms PlainEvents.proxy_base_into
end PTX.Model.ExecutionGraph
