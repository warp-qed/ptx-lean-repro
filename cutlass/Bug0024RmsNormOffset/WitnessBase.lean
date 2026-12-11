import cutlass.Bug0024RmsNormOffset.CorrectnessProof

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model
set_option maxHeartbeats 400000

/-- Events appearing in `BUG-0024`: ordinary memory ops, warp shuffles, thread start/exit,
and launch boundaries, with no asynchronous, barrier, mbarrier, MMA, WGMMA, or proxy-fence ops. -/
def SimpleEvent (event : Event SymbolicByte) : Prop :=
  (match event.origin with | .asynchronous _ _ _ _ => False | _ => True) ∧
  (match event.kind with
    | .memory _ | .shuffle _ | .threadStart | .threadExit | .boundary _ => True
    | _ => False)

def SimpleEvents (g : ExecutionGraph SymbolicByte) : Prop :=
  ∀ id event, g.event? id = some event → SimpleEvent event

section Simple
variable (g : ExecutionGraph SymbolicByte) (simple : SimpleEvents g)
include simple

theorem SimpleEvents.no_asyncIssue (id : Nat) : g.asyncIssue? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.asyncIssue?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.asyncIssue?]

theorem SimpleEvents.no_asyncWait (id : Nat) : g.asyncWait? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.asyncWait?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.asyncWait?]

theorem SimpleEvents.no_mbarrier (id : Nat) : g.mbarrier? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.mbarrier?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.mbarrier?]

theorem SimpleEvents.no_mma16816 (id : Nat) : g.mma16816? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.mma16816?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.mma16816?]

theorem SimpleEvents.no_ldMatrix (id : Nat) : g.ldMatrix? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.ldMatrix?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.ldMatrix?]

theorem SimpleEvents.no_wgmmaIssue (id : Nat) : g.wgmmaIssue? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.wgmmaIssue?]

theorem SimpleEvents.no_wgmmaControl (id : Nat) : g.wgmmaControl? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.wgmmaControl?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.wgmmaControl?]

theorem SimpleEvents.no_proxyFence (id : Nat) : g.proxyFence? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.proxyFence?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.proxyFence?]

theorem SimpleEvents.no_barrierArrival (id : Nat) : g.barrierArrival? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.barrierArrival?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;>
      simp_all [SimpleEvent, ExecutionGraph.barrierArrival?, Event.barrierArrival?]

theorem SimpleEvents.no_barrierReturn (id : Nat) : g.barrierReturn? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.barrierReturn?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;>
      simp_all [SimpleEvent, ExecutionGraph.barrierReturn?, Event.barrierReturn?]

theorem SimpleEvents.no_placementRead (id : Nat) : g.placementRead? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.placementRead?, he]
  | some ev =>
    have hp := simple id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [SimpleEvent, ExecutionGraph.placementRead?]

theorem SimpleEvents.no_asynchronous (id : Nat) (ev : Event SymbolicByte)
    (t : ThreadId) (inst agent slot : Nat) (he : g.event? id = some ev) :
    ev.origin ≠ .asynchronous t inst agent slot := by
  intro h; have hp := simple id ev he; simp [SimpleEvent, h] at hp

theorem SimpleEvents.no_mbarrier_kind (id : Nat) (ev : Event SymbolicByte)
    (rec : MBarrierRecord) (he : g.event? id = some ev) : ev.kind ≠ .mbarrier rec := by
  intro h; have hp := simple id ev he; simp [SimpleEvent, h] at hp

theorem SimpleEvents.no_proxy_kind (id : Nat) (ev : Event SymbolicByte)
    (f : ProxyFence) (he : g.event? id = some ev) : ev.kind ≠ .proxyFence f := by
  intro h; have hp := simple id ev he; simp [SimpleEvent, h] at hp

theorem SimpleEvents.async_origins_unique : g.uniqueAsyncOrigins := by
  intro x _ first _ t inst agent slot hx _ ho _
  exact False.elim (SimpleEvents.no_asynchronous g simple x first t inst agent slot hx ho)

theorem SimpleEvents.async_identities : g.AsyncIdentityRules := by
  constructor
  · intros; simp_all [SimpleEvents.no_asyncIssue g simple]
  · intros; simp_all [SimpleEvents.no_asyncIssue g simple]
  · intro id ev _ he hid
    have hp := simple id ev he
    cases ho : ev.origin <;> simp_all [SimpleEvent, EventOrigin.asyncIdentity?]

theorem SimpleEvents.barriers (geom : LaunchGeometry) (m : BarrierMatching) :
    g.FullCTABarrierRules geom m := by
  constructor <;> intros <;>
    simp_all [ExecutionGraph.PairedBarrierReturns, SimpleEvents.no_barrierArrival g simple,
      SimpleEvents.no_barrierReturn g simple]

theorem SimpleEvents.mbarriers : g.MBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  constructor
  · intro _; simp [ExecutionGraph.emptyMBarrierMatching]
  · intro id _ hm; rw [SimpleEvents.no_mbarrier g simple] at hm; cases hm
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intro _; rfl
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]

theorem SimpleEvents.mma (geom : LaunchGeometry) (m : Mma16816Matching) :
    g.Mma16816Protocol geom m := by
  constructor <;> intros <;> simp_all [SimpleEvents.no_mma16816 g simple]

theorem SimpleEvents.ldMatrix (geom : LaunchGeometry) (m : LdMatrixMatching) :
    g.LdMatrixProtocol geom m := by
  constructor <;> intros <;> simp_all [SimpleEvents.no_ldMatrix g simple]

theorem SimpleEvents.wgmma {kernel : KernelLaunch} (exec : ExecutionCandidate kernel)
    (m : WgmmaMatching) (ctrl : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    g.WgmmaProtocol exec m ctrl cause := by
  constructor
  · constructor <;> intros <;> simp_all [SimpleEvents.no_wgmmaIssue g simple]
  · constructor <;> intros <;> simp_all [SimpleEvents.no_wgmmaControl g simple]
  · simp [ExecutionGraph.WgmmaResultRule, SimpleEvents.no_wgmmaIssue g simple]

theorem SimpleEvents.bulk_completion : g.BulkCompletionProtocol := by
  have hnc : ∀ i c, ¬ g.bulkCompleteTxOf i c := by
    rintro i c ⟨_, _, _, _, _, _, _, _, hm, _⟩
    rw [SimpleEvents.no_mbarrier g simple] at hm; cases hm
  constructor
  · intros; simp_all [SimpleEvents.no_asyncIssue g simple]
  · intro i a _ ha _; exact False.elim (hnc i a ha)
  · intro id ev rec _ he _ hk _; exact False.elim (SimpleEvents.no_mbarrier_kind g simple id ev rec he hk)

theorem SimpleEvents.copy_mbarrier_completion :
    g.CopyMBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  have hna : ∀ i a, ¬ g.copyMBarrierArrivalOf i a := by
    rintro i a ⟨_, _, _, _, _, _, _, _, hm, _⟩
    rw [SimpleEvents.no_mbarrier g simple] at hm; cases hm
  have hnr : ∀ i r, ¬ g.copyMBarrierReserveOf i r := by
    rintro i r ⟨_, _, _, ev, _, ctrl, _, _, he, _, _, _, hk, _⟩
    exact SimpleEvents.no_mbarrier_kind g simple r ev ctrl he hk
  constructor
  · intros; simp_all [SimpleEvents.no_asyncIssue g simple]
  · intro i a _ ha _; exact False.elim (hna i a ha)
  · intros; simp_all [SimpleEvents.no_asyncIssue g simple]
  · intro i a _ ha _; exact False.elim (hnr i a ha)
  · intro i _ a _ ha; exact False.elim (hna i a ha)
  · intro id ev ctrl _ _ _ _ _ he _ hk _; exact False.elim (SimpleEvents.no_mbarrier_kind g simple id ev ctrl he hk)
  · intro id _ _ hm _; rw [SimpleEvents.no_mbarrier g simple] at hm; cases hm

theorem SimpleEvents.copy_order_completion
    (noRelease : ∀ id ev, g.event? id = some ev → ev.hasRelease = false)
    (noSC : ∀ x y, ¬ g.sc x y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (a b : Nat) (ho : g.copyAwareOrder barriers mbarriers a b) :
    g.completionSW a b := by
  have noRelPat : ∀ first wr, ¬ g.ordinaryReleasePattern first wr := by
    rintro first wr (⟨_, _, ev, he, hr⟩ | ⟨_, _, (⟨ev, he, ⟨_, _, hk, _⟩⟩ | ⟨_, ev, _, _, he, _, _, hr⟩)⟩)
    · rw [noRelease first ev he] at hr; cases hr
    · have hp := simple first ev he; simp [SimpleEvent, hk] at hp
    · rw [noRelease first ev he] at hr; cases hr
  rcases ho with hord | hrel | hmb | hiss | hcp | hgrp
  · rcases hord with hsc | hbar | hrel | hcomp
    · exact False.elim (noSC a b hsc)
    · obtain ⟨ev, _, _, _, _, _, hx, _, _, _, hk, _⟩ := hbar
      have hp := simple a ev hx; simp [SimpleEvent, hk] at hp
    · obtain ⟨wr, _, hr, _⟩ := hrel; exact False.elim (noRelPat a wr hr)
    · exact hcomp
  · obtain ⟨wr, _, hr, _⟩ := hrel
    rcases hr with hr | ⟨i, _, ⟨_, _, _, hi, _⟩, _⟩
    · exact False.elim (noRelPat a wr hr)
    · rw [SimpleEvents.no_asyncIssue g simple] at hi; cases hi
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ := hmb
    rw [SimpleEvents.no_mbarrier g simple] at hr; cases hr
  · obtain ⟨⟨_, _, _, hi, _⟩, _⟩ := hiss
    rw [SimpleEvents.no_asyncIssue g simple] at hi; cases hi
  · obtain ⟨_, _, _, _, _, hi, _⟩ := hcp
    rw [SimpleEvents.no_asyncIssue g simple] at hi; cases hi
  · obtain ⟨_, _, _, _, _, _, hw, _⟩ := hgrp
    rw [SimpleEvents.no_asyncWait g simple] at hw; cases hw

theorem SimpleEvents.base_forward
    (noRelease : ∀ id ev, g.event? id = some ev → ev.hasRelease = false)
    (noSC : ∀ x y, ¬ g.sc x y)
    (poForward : ∀ x y, g.po x y → x < y)
    (completionForward : ∀ x y, g.completionSW x y → x < y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (hb : g.wgmmaAwareBaseCausality barriers mbarriers x y) : x < y := by
  have hcopyBase : ∀ a b, g.copyAwareBaseCausality barriers mbarriers a b → a < b := by
    intro a b hb'
    induction hb' with
    | edge h =>
      rcases h with hpo | hco
      · exact poForward _ _ hpo
      · exact completionForward _ _ (SimpleEvents.copy_order_completion g simple noRelease noSC barriers mbarriers _ _ hco)
    | tail _ h ih =>
      apply Nat.lt_trans ih
      rcases h with hpo | hco
      · exact poForward _ _ hpo
      · exact completionForward _ _ (SimpleEvents.copy_order_completion g simple noRelease noSC barriers mbarriers _ _ hco)
  induction hb with
  | edge h =>
    rcases h with hcb | ⟨_, ev, f, _, _, _, he, hk, _⟩
    · exact hcopyBase _ _ hcb
    · exact False.elim (SimpleEvents.no_proxy_kind g simple _ ev f he hk)
  | tail _ h ih =>
    apply Nat.lt_trans ih
    rcases h with hcb | ⟨_, ev, f, _, _, _, he, hk, _⟩
    · exact hcopyBase _ _ hcb
    · exact False.elim (SimpleEvents.no_proxy_kind g simple _ ev f he hk)

theorem SimpleEvents.cause_forward
    (noRelease : ∀ id ev, g.event? id = some ev → ev.hasRelease = false)
    (noSC : ∀ x y, ¬ g.sc x y)
    (poForward : ∀ x y, g.po x y → x < y)
    (completionForward : ∀ x y, g.completionSW x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) (h : g.wgmmaAwareCause barriers mbarriers byte x y) :
    x < y := by
  have hbase := SimpleEvents.base_forward g simple noRelease noSC poForward completionForward barriers mbarriers
  have hproxy : ∀ a b, g.proxyPreservedBaseFor (g.wgmmaAwareBaseCausality barriers mbarriers) byte a b → a < b := by
    intro a b hp
    rcases hp with (hb | hd) | hc
    · obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := hb
      rcases hp with ⟨_, _, _, hb⟩ | ⟨_, _, _, hb⟩ | ⟨_, f, ⟨ev, r, _, he, hk, _⟩, _⟩ |
          ⟨_, f, ⟨ev, r, _, he, hk, _⟩, _⟩ | ⟨f, _, ⟨ev, r, _, he, hk, _⟩, _⟩
      · exact hbase a b hb
      · exact hbase a b hb
      · exact False.elim (SimpleEvents.no_proxy_kind g simple f ev r he hk)
      · exact False.elim (SimpleEvents.no_proxy_kind g simple f ev r he hk)
      · exact False.elim (SimpleEvents.no_proxy_kind g simple f ev r he hk)
    · obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, hr, _⟩, _⟩ := hd
      rw [SimpleEvents.no_proxyFence g simple] at hr; cases hr
    · obtain ⟨_, _, _, _, first, finish, _, _, _, _, _, hbef, hcomp, haft⟩ := hc
      have hl : a ≤ first := by rcases hbef with rfl | h; exact Nat.le_refl _; exact Nat.le_of_lt (hbase _ _ h)
      have hr : finish ≤ b := by rcases haft with rfl | h; exact Nat.le_refl _; exact Nat.le_of_lt (hbase _ _ h)
      have hm := completionForward first finish hcomp
      omega
  have hb := (g.wgmmaAwareCause_iff_without_completions barriers mbarriers
    (SimpleEvents.no_mbarrier g simple) (SimpleEvents.no_asyncWait g simple) byte x y).mp h
  rcases hb with hp | ⟨mid, ho, hp⟩
  · exact hproxy x y hp
  · exact Nat.lt_trans (ExecutionGraph.observation_forward_of_rf_forward g rfForward x mid ho) (hproxy mid y hp)

end Simple

end Cutlass.Bug0024RmsNormOffset
