import cutlass.Bug0001CpAsyncScale.CorrectnessProof

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model
set_option maxHeartbeats 400000

/-- Events appearing in `BUG-0001`: ordinary memory ops, `cp.async` issue/commit/wait
(`.copy` family), CTA `bar.sync 0`, thread start/exit, and launch boundaries — with no
mbarrier, shuffle, MMA, ldmatrix, WGMMA, proxy-fence, or placement-read ops. -/
def CpBarEvent (event : Event SymbolicByte) : Prop :=
  match event.kind with
  | .memory _ => True
  | .asyncIssue rec => rec.completion = .group .copy
  | .asyncCommit .copy => True
  | .asyncWait w => w.family = .copy ∧ w.completion = .full
  | .barrierArrive use => use.resource = 0 ∧ use.count = none
  | .barrierReturn use => use.resource = 0 ∧ use.count = none
  | .threadStart | .threadExit | .boundary _ => True
  | _ => False

def CpBarEvents (g : ExecutionGraph SymbolicByte) : Prop :=
  ∀ id event, g.event? id = some event → CpBarEvent event

section CpBar
variable (g : ExecutionGraph SymbolicByte) (cpbar : CpBarEvents g)
include cpbar

theorem CpBarEvents.no_mbarrier (id : Nat) : g.mbarrier? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.mbarrier?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.mbarrier?]

theorem CpBarEvents.no_shuffle (id : Nat) : g.shuffle? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.shuffle?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.shuffle?, Event.shuffle?]

theorem CpBarEvents.no_mma16816 (id : Nat) : g.mma16816? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.mma16816?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.mma16816?]

theorem CpBarEvents.no_ldMatrix (id : Nat) : g.ldMatrix? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.ldMatrix?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.ldMatrix?]

theorem CpBarEvents.no_wgmmaIssue (id : Nat) : g.wgmmaIssue? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.wgmmaIssue?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.wgmmaIssue?]

theorem CpBarEvents.no_wgmmaControl (id : Nat) : g.wgmmaControl? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.wgmmaControl?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.wgmmaControl?]

theorem CpBarEvents.no_proxyFence (id : Nat) : g.proxyFence? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.proxyFence?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.proxyFence?]

theorem CpBarEvents.no_placementRead (id : Nat) : g.placementRead? id = none := by
  cases he : g.event? id with
  | none => simp [ExecutionGraph.placementRead?, he]
  | some ev =>
    have hp := cpbar id ev he
    rcases ev with ⟨o, k⟩; cases o <;> cases k <;> simp_all [CpBarEvent, ExecutionGraph.placementRead?]

theorem CpBarEvents.no_mbarrier_kind (id : Nat) (ev : Event SymbolicByte)
    (rec : MBarrierRecord) (he : g.event? id = some ev) : ev.kind ≠ .mbarrier rec := by
  intro h; have hp := cpbar id ev he; simp [CpBarEvent, h] at hp

theorem CpBarEvents.no_proxy_kind (id : Nat) (ev : Event SymbolicByte)
    (f : ProxyFence) (he : g.event? id = some ev) : ev.kind ≠ .proxyFence f := by
  intro h; have hp := cpbar id ev he; simp [CpBarEvent, h] at hp

theorem CpBarEvents.asyncIssue_is_copy (id : Nat) (pt : ProgramPoint) (rec : AsyncIssueRecord)
    (h : g.asyncIssue? id = some (pt, rec)) : rec.completion = .group .copy := by
  unfold ExecutionGraph.asyncIssue? at h
  cases he : g.event? id with
  | none => simp [he] at h
  | some ev =>
    have hp := cpbar id ev he
    rw [he] at h; rcases ev with ⟨o, k⟩
    cases o <;> cases k <;> simp_all [CpBarEvent]

theorem CpBarEvents.asyncWait_is_copy (id : Nat) (pt : ProgramPoint) (w : AsyncWait)
    (h : g.asyncWait? id = some (pt, w)) : w.family = .copy ∧ w.completion = .full := by
  unfold ExecutionGraph.asyncWait? at h
  cases he : g.event? id with
  | none => simp [he] at h
  | some ev =>
    have hp := cpbar id ev he
    rw [he] at h; rcases ev with ⟨o, k⟩
    cases o <;> cases k <;> simp_all [CpBarEvent]

theorem CpBarEvents.mbarriers : g.MBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  constructor
  · intro _; simp [ExecutionGraph.emptyMBarrierMatching]
  · intro id _ hm; rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intro _; rfl
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]
  · intros; simp_all [ExecutionGraph.mbarrierPosition, ExecutionGraph.emptyMBarrierMatching]

theorem CpBarEvents.shuffles (geom : LaunchGeometry) (m : ShuffleMatching) :
    g.ShuffleRules geom m := by
  constructor <;> intros <;> simp_all [CpBarEvents.no_shuffle g cpbar]

theorem CpBarEvents.mma (geom : LaunchGeometry) (m : Mma16816Matching) :
    g.Mma16816Protocol geom m := by
  constructor <;> intros <;> simp_all [CpBarEvents.no_mma16816 g cpbar]

theorem CpBarEvents.ldMatrix (geom : LaunchGeometry) (m : LdMatrixMatching) :
    g.LdMatrixProtocol geom m := by
  constructor <;> intros <;> simp_all [CpBarEvents.no_ldMatrix g cpbar]

theorem CpBarEvents.wgmma {kernel : KernelLaunch} (exec : ExecutionCandidate kernel)
    (m : WgmmaMatching) (ctrl : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    g.WgmmaProtocol exec m ctrl cause := by
  constructor
  · constructor <;> intros <;> simp_all [CpBarEvents.no_wgmmaIssue g cpbar]
  · constructor <;> intros <;> simp_all [CpBarEvents.no_wgmmaControl g cpbar]
  · simp [ExecutionGraph.WgmmaResultRule, CpBarEvents.no_wgmmaIssue g cpbar]

theorem CpBarEvents.bulk_completion : g.BulkCompletionProtocol := by
  have hnc : ∀ i c, ¬ g.bulkCompleteTxOf i c := by
    rintro i c ⟨_, _, _, _, _, _, _, _, hm, _⟩
    rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm
  constructor
  · intro i pt rec addr bytes hi hc
    have hcp := CpBarEvents.asyncIssue_is_copy g cpbar i pt rec hi
    rw [hcp] at hc; cases hc
  · intro i a _ ha _; exact False.elim (hnc i a ha)
  · intro id ev rec _ he _ hk _; exact False.elim (CpBarEvents.no_mbarrier_kind g cpbar id ev rec he hk)

theorem CpBarEvents.copy_mbarrier_completion :
    g.CopyMBarrierProtocol ExecutionGraph.emptyMBarrierMatching := by
  have hna : ∀ i a, ¬ g.copyMBarrierArrivalOf i a := by
    rintro i a ⟨_, _, _, _, _, _, _, _, hm, _⟩
    rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm
  have hnr : ∀ i r, ¬ g.copyMBarrierReserveOf i r := by
    rintro i r ⟨_, _, _, ev, _, ctrl, _, _, he, _, _, _, hk, _⟩
    exact CpBarEvents.no_mbarrier_kind g cpbar r ev ctrl he hk
  constructor
  · intro i pt rec addr inc hi hc
    have hcp := CpBarEvents.asyncIssue_is_copy g cpbar i pt rec hi
    rw [hcp] at hc; cases hc
  · intro i a _ ha _; exact False.elim (hna i a ha)
  · intro i pt rec addr hi hc
    have hcp := CpBarEvents.asyncIssue_is_copy g cpbar i pt rec hi
    rw [hcp] at hc; cases hc
  · intro i a _ ha _; exact False.elim (hnr i a ha)
  · intro i _ a _ ha; exact False.elim (hna i a ha)
  · intro id ev ctrl _ _ _ _ _ he _ hk _; exact False.elim (CpBarEvents.no_mbarrier_kind g cpbar id ev ctrl he hk)
  · intro id _ _ hm _; rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm

theorem CpBarEvents.no_bulkCompletionCause (mbarriers : MBarrierMatching) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ g.bulkCompletionCause mbarriers base byte x y := by
  rintro ⟨_, _, _, ⟨_, _, _, _, _, _, hm, _⟩, _⟩
  rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm

theorem CpBarEvents.no_bulkGroupCompletionCause (base : Rel Nat) (byte : PhysicalByte) (x y : Nat) :
    ¬ g.bulkGroupCompletionCause base byte x y := by
  rintro ⟨_, _, _, _, _, hw, hfam, _⟩
  have hcp := (CpBarEvents.asyncWait_is_copy g cpbar _ _ _ hw).1
  rw [hcp] at hfam; cases hfam

theorem CpBarEvents.no_copyMBarrierCause (mbarriers : MBarrierMatching) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ g.copyMBarrierCause mbarriers base byte x y := by
  rintro ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, hm, _⟩, _⟩
  rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm

theorem CpBarEvents.no_bulkToWgmmaCause (mbarriers : MBarrierMatching) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ g.bulkToWgmmaCause mbarriers base byte x y := by
  rintro ⟨_, _, _, _, ⟨_, _, _, _, _, _, hm, _⟩, _⟩
  rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm

theorem CpBarEvents.no_copyMBarrierToWgmmaCause (mbarriers : MBarrierMatching) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ g.copyMBarrierToWgmmaCause mbarriers base byte x y := by
  rintro ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, _, _, hm, _⟩, _⟩
  rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm

theorem CpBarEvents.no_wgmmaGroupCompletionCause (base : Rel Nat) (byte : PhysicalByte) (x y : Nat) :
    ¬ g.wgmmaGroupCompletionCause base byte x y := by
  rintro ⟨_, _, _, _, _, _, _, hw, hfam, _⟩
  have hcp := (CpBarEvents.asyncWait_is_copy g cpbar _ _ _ hw).1
  rw [hcp] at hfam; cases hfam

theorem CpBarEvents.no_tmaDescriptorCompletionCause (mbarriers : MBarrierMatching) (base : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) :
    ¬ g.tmaDescriptorCompletionCause mbarriers base byte x y := by
  rintro ⟨_, _, _, ⟨_, _, _, _, _, hm, _⟩, _⟩
  rw [CpBarEvents.no_mbarrier g cpbar] at hm; cases hm

/-- Any rank function strictly increasing along `po`, `barrierSW`, `completionSW`,
`asyncIssueOrder`, `copyReadWriteOrder`, `groupCompletionOrder`, and `rf` is strictly
increasing along `wgmmaAwareCause`. -/
theorem CpBarEvents.cause_rank_lt (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (rank : Nat → Nat)
    (noRelease : ∀ id ev, g.event? id = some ev → ev.hasRelease = false)
    (noSC : ∀ x y, ¬ g.sc x y)
    (poRank : ∀ x y, g.po x y → rank x < rank y)
    (barRank : ∀ x y, g.barrierSW barriers x y → rank x < rank y)
    (compRank : ∀ x y, g.completionSW x y → rank x < rank y)
    (issueRank : ∀ x y, g.asyncIssueOrder x y → rank x < rank y)
    (cpRwRank : ∀ x y, g.copyReadWriteOrder x y → rank x < rank y)
    (grpRank : ∀ x y, g.groupCompletionOrder x y → rank x < rank y)
    (rfRank : ∀ byte x y, g.rf byte (.event x) y → rank x < rank y)
    (byte : PhysicalByte) (x y : Nat) (h : g.wgmmaAwareCause barriers mbarriers byte x y) :
    rank x < rank y := by
  have noRelPat : ∀ first wr, ¬ g.ordinaryReleasePattern first wr := by
    rintro first wr (⟨_, _, ev, he, hr⟩ | ⟨_, _, (⟨ev, he, ⟨_, _, hk, _⟩⟩ | ⟨_, ev, _, _, he, _, _, hr⟩)⟩)
    · rw [noRelease first ev he] at hr; cases hr
    · have hp := cpbar first ev he; simp [CpBarEvent, hk] at hp
    · rw [noRelease first ev he] at hr; cases hr
  have hcopyOrder : ∀ a b, g.copyAwareOrder barriers mbarriers a b → rank a < rank b := by
    intro a b ho
    rcases ho with hord | hrel | hmb | hiss | hcp | hgrp
    · rcases hord with hsc | hbar | hrel | hcomp
      · exact False.elim (noSC a b hsc)
      · exact barRank a b hbar
      · obtain ⟨wr, _, hr, _⟩ := hrel; exact False.elim (noRelPat a wr hr)
      · exact compRank a b hcomp
    · obtain ⟨wr, _, hr, _⟩ := hrel
      rcases hr with hr | ⟨_, ev, _, _, _, he, hrf⟩
      · exact False.elim (noRelPat a wr hr)
      · obtain ⟨_, _, hk, _⟩ := hrf
        have hp := cpbar a ev he; simp [CpBarEvent, hk] at hp
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ := hmb
      rw [CpBarEvents.no_mbarrier g cpbar] at hr; cases hr
    · exact issueRank a b hiss
    · exact cpRwRank a b hcp
    · exact grpRank a b hgrp
  have hcopyBase : ∀ a b, g.copyAwareBaseCausality barriers mbarriers a b → rank a < rank b := by
    intro a b hb
    induction hb with
    | edge h => rcases h with hpo | hco; exact poRank _ _ hpo; exact hcopyOrder _ _ hco
    | tail _ h ih =>
      apply Nat.lt_trans ih
      rcases h with hpo | hco; exact poRank _ _ hpo; exact hcopyOrder _ _ hco
  have hbase : ∀ a b, g.wgmmaAwareBaseCausality barriers mbarriers a b → rank a < rank b := by
    intro a b hb
    induction hb with
    | edge h =>
      rcases h with hcb | ⟨_, ev, f, _, _, _, he, hk, _⟩
      · exact hcopyBase _ _ hcb
      · exact False.elim (CpBarEvents.no_proxy_kind g cpbar _ ev f he hk)
    | tail _ h ih =>
      apply Nat.lt_trans ih
      rcases h with hcb | ⟨_, ev, f, _, _, _, he, hk, _⟩
      · exact hcopyBase _ _ hcb
      · exact False.elim (CpBarEvents.no_proxy_kind g cpbar _ ev f he hk)
  have hobs : ∀ a b, g.toByteGraph.Observation g.po a b → rank a < rank b := by
    intro a b ho
    induction ho with
    | direct _ hrf => obtain ⟨b0, hrf⟩ := hrf; exact rfRank b0 _ _ hrf
    | throughRMW _ _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2
  have hproxy : ∀ a b, g.wgmmaAwareProxyPreserved barriers mbarriers byte a b → rank a < rank b := by
    intro a b hp
    rcases hp with ((hb | hd) | hc) | hbulk | hbgrp | hcm | hbw | hcmw | hwg | htma
    · obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := hb
      rcases hp with ⟨_, _, _, hb⟩ | ⟨_, _, _, hb⟩ | ⟨_, f, ⟨ev, r, _, he, hk, _⟩, _⟩ |
          ⟨_, f, ⟨ev, r, _, he, hk, _⟩, _⟩ | ⟨f, _, ⟨ev, r, _, he, hk, _⟩, _⟩
      · exact hbase a b hb
      · exact hbase a b hb
      · exact False.elim (CpBarEvents.no_proxy_kind g cpbar f ev r he hk)
      · exact False.elim (CpBarEvents.no_proxy_kind g cpbar f ev r he hk)
      · exact False.elim (CpBarEvents.no_proxy_kind g cpbar f ev r he hk)
    · obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, hr, _⟩, _⟩ := hd
      rw [CpBarEvents.no_proxyFence g cpbar] at hr; cases hr
    · obtain ⟨_, _, _, _, first, finish, _, _, _, _, _, hbef, hcomp, haft⟩ := hc
      have hl : rank a ≤ rank first := by
        rcases hbef with rfl | h; exact Nat.le_refl _; exact Nat.le_of_lt (hbase _ _ h)
      have hr : rank finish ≤ rank b := by
        rcases haft with rfl | h; exact Nat.le_refl _; exact Nat.le_of_lt (hbase _ _ h)
      have hm := compRank first finish hcomp
      omega
    · exact False.elim (CpBarEvents.no_bulkCompletionCause g cpbar mbarriers _ byte a b hbulk)
    · exact False.elim (CpBarEvents.no_bulkGroupCompletionCause g cpbar _ byte a b hbgrp)
    · exact False.elim (CpBarEvents.no_copyMBarrierCause g cpbar mbarriers _ byte a b hcm)
    · exact False.elim (CpBarEvents.no_bulkToWgmmaCause g cpbar mbarriers _ byte a b hbw)
    · exact False.elim (CpBarEvents.no_copyMBarrierToWgmmaCause g cpbar mbarriers _ byte a b hcmw)
    · exact False.elim (CpBarEvents.no_wgmmaGroupCompletionCause g cpbar _ byte a b hwg)
    · exact False.elim (CpBarEvents.no_tmaDescriptorCompletionCause g cpbar mbarriers _ byte a b htma)
  rcases h with hp | ⟨mid, ho, hp⟩
  · exact hproxy x y hp
  · exact Nat.lt_trans (hobs x mid ho) (hproxy mid y hp)

end CpBar

end Cutlass.Bug0001CpAsyncScale
