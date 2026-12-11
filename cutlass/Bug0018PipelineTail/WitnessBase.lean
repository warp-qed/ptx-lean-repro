import Common.Proof.Execution.State.PlainEventRules
import cutlass.Bug0018PipelineTail.BuggyTraceProof
import cutlass.Bug0018PipelineTail.CorrectnessProof

namespace Cutlass.Bug0018PipelineTail
open PTX.Model
set_option maxHeartbeats 400000

/-! ### Forward Causality for `PlainEvents` Graphs with Release/Acquire -/

theorem plain_ordinary_release_le (g : ExecutionGraph SymbolicByte)
    (poForward : ∀ x y, g.po x y → x < y) (first w : Nat)
    (h : g.ordinaryReleasePattern first w) : first ≤ w := by
  rcases h with ⟨rfl, _, _⟩ | ⟨hpo, _, _⟩
  · exact le_rfl
  · exact Nat.le_of_lt (poForward first w hpo)

theorem plain_ordinary_acquire_le (g : ExecutionGraph SymbolicByte)
    (poForward : ∀ x y, g.po x y → x < y) (r last : Nat)
    (h : g.ordinaryAcquirePattern r last) : r ≤ last := by
  rcases h with ⟨rfl, _, _⟩ | ⟨hpo, _, _⟩
  · exact le_rfl
  · exact Nat.le_of_lt (poForward r last hpo)

theorem plain_acquireReleaseSW_forward (g : ExecutionGraph SymbolicByte)
    (poForward : ∀ x y, g.po x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y) (x y : Nat)
    (h : g.acquireReleaseSW x y) : x < y := by
  obtain ⟨w, r, hrel, hacq, hobs, _⟩ := h
  have h1 := plain_ordinary_release_le g poForward x w hrel
  have h2 := ExecutionGraph.observation_forward_of_rf_forward g rfForward w r hobs
  have h3 := plain_ordinary_acquire_le g poForward r y hacq
  omega

theorem plain_copy_order_forward_relacq (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (noSC : ∀ x y, ¬ g.sc x y)
    (poForward : ∀ x y, g.po x y → x < y)
    (completionForward : ∀ x y, g.completionSW x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat)
    (h : g.copyAwareOrder barriers mbarriers x y) : x < y := by
  rcases h with hordinary | hrelease | hmbarrier | hissue | hcopy | hgroup
  · rcases hordinary with hsc | hbar | hrel | hcomp
    · exact False.elim (noSC x y hsc)
    · obtain ⟨a, _, _, _, _, _, hx, _, _, _, hk, _⟩ := hbar
      have hp := plain x a hx; simp [PlainEvent, hk] at hp
    · exact plain_acquireReleaseSW_forward g poForward rfForward x y hrel
    · exact completionForward x y hcomp
  · obtain ⟨w, r, hrel, hacq, hobs, _⟩ := hrelease
    have h1 : x ≤ w := by
      rcases hrel with hord | hasync
      · exact plain_ordinary_release_le g poForward x w hord
      · exact False.elim (ExecutionGraph.PlainEvents.no_async_release g plain x w hasync)
    have h2 := ExecutionGraph.observation_forward_of_rf_forward g rfForward w r hobs
    have h3 : r ≤ y := by
      rcases hacq with hord | hasync
      · exact plain_ordinary_acquire_le g poForward r y hord
      · obtain ⟨_, _, ev, _, _, _, hev, hf⟩ := hasync
        have hp := plain y ev hev
        rcases ev with ⟨_, ek⟩
        cases ek <;> simp [PlainEvent, Event.acquireFence] at hp hf
    omega
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hr, _⟩ := hmbarrier
    rw [ExecutionGraph.PlainEvents.no_mbarrier g plain] at hr; cases hr
  · exact False.elim (ExecutionGraph.PlainEvents.no_async_effect g plain x y hissue.1)
  · obtain ⟨_, _, _, _, _, hi, _⟩ := hcopy
    rw [ExecutionGraph.PlainEvents.no_asyncIssue g plain] at hi; cases hi
  · obtain ⟨_, _, _, _, _, _, hw, _⟩ := hgroup
    rw [ExecutionGraph.PlainEvents.no_asyncWait g plain] at hw; cases hw

theorem plain_cause_forward_relacq (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (noSC : ∀ x y, ¬ g.sc x y)
    (poForward : ∀ x y, g.po x y → x < y)
    (completionForward : ∀ x y, g.completionSW x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat)
    (h : g.wgmmaAwareCause barriers mbarriers byte x y) : x < y := by
  have hcopy_base : ∀ a b, g.copyAwareBaseCausality barriers mbarriers a b → a < b := by
    intro a b hcb
    induction hcb with
    | edge h =>
      rcases h with hpo | hco
      · exact poForward _ _ hpo
      · exact plain_copy_order_forward_relacq g plain noSC poForward completionForward rfForward barriers mbarriers _ _ hco
    | tail _ h ih =>
      apply Nat.lt_trans ih
      rcases h with hpo | hco
      · exact poForward _ _ hpo
      · exact plain_copy_order_forward_relacq g plain noSC poForward completionForward rfForward barriers mbarriers _ _ hco
  have hbase : ∀ a b, g.wgmmaAwareBaseCausality barriers mbarriers a b → a < b := by
    intro a b hwb
    induction hwb with
    | edge h =>
      rcases h with hcb | hf
      · exact hcopy_base _ _ hcb
      · exact False.elim (ExecutionGraph.PlainEvents.no_wgmma_proxy_order g plain _ _ hf)
    | tail _ h ih =>
      apply Nat.lt_trans ih
      rcases h with hcb | hf
      · exact hcopy_base _ _ hcb
      · exact False.elim (ExecutionGraph.PlainEvents.no_wgmma_proxy_order g plain _ _ hf)
  have hb := (g.wgmmaAwareCause_iff_without_completions barriers mbarriers
    (ExecutionGraph.PlainEvents.no_mbarrier g plain)
    (ExecutionGraph.PlainEvents.no_asyncWait g plain) byte x y).mp h
  rcases hb with hp | ⟨middle, ho, hp⟩
  · exact ExecutionGraph.PlainEvents.proxy_base_forward g plain _ hbase completionForward byte x y hp
  · exact Nat.lt_trans (ExecutionGraph.observation_forward_of_rf_forward g rfForward x middle ho)
      (ExecutionGraph.PlainEvents.proxy_base_forward g plain _ hbase completionForward byte middle y hp)

/-! ### Generic Unique-Writer `CandidateConstraints` Constructor -/

def uniqueWriterRF (uniqueWriter : PhysicalByte → Option Nat)
    (byte : PhysicalByte) (src : WriteSource) (rd : Nat)
    (readsByte : Nat → PhysicalByte → Prop) : Prop :=
  readsByte rd byte ∧
    src = match uniqueWriter byte with
      | none => .initial
      | some wid => .event wid

def uniqueWriterCO (uniqueWriter : PhysicalByte → Option Nat)
    (byte : PhysicalByte) (a b : WriteSource) : Prop :=
  ∃ wid, uniqueWriter byte = some wid ∧ a = .initial ∧ b = .event wid

theorem build_unique_writer_constraints {K : KernelLaunch}
    (obs : ObservedExecution K)
    (uniqueWriter : PhysicalByte → Option Nat)
    (w : ConsistencyWitness)
    (hcomplete : obs.execution.Complete)
    (hrf_def : ∀ byte src rd, w.rf byte src rd ↔
      (w.graph (.single obs)).toByteGraph.readsByte rd byte ∧
      src = match uniqueWriter byte with | none => .initial | some wid => .event wid)
    (hco_def : ∀ byte a b, w.co byte a b ↔
      ∃ wid, uniqueWriter byte = some wid ∧ a = .initial ∧ b = .event wid)
    (hsc_empty : ∀ x y, ¬ w.sc x y)
    (hmbar : w.mbarriers = ExecutionGraph.emptyMBarrierMatching)
    (hplain : (w.graph (.single obs)).PlainEvents)
    (hno_sc : ∀ id e, (w.graph (.single obs)).event? id = some e → ¬ e.scFence)
    (hno_rmw : ∀ id, ¬ (w.graph (.single obs)).toByteGraph.rmw id)
    (hown : (w.graph (.single obs)).eventOwnership)
    (hpp_unique : (w.graph (.single obs)).uniqueProgramPoints)
    (hpo_fwd : ∀ x y, (w.graph (.single obs)).po x y → x < y)
    (hcomp_fwd : ∀ x y, (w.graph (.single obs)).completionSW x y → x < y)
    (hunique_write : ∀ wid byte v, (w.graph (.single obs)).toByteGraph.writes wid byte v →
      uniqueWriter byte = some wid)
    (hwriter_exists : ∀ byte wid, uniqueWriter byte = some wid →
      ∃ v, (w.graph (.single obs)).toByteGraph.writes wid byte v)
    (hrf_fwd : ∀ byte wid rd, uniqueWriter byte = some wid →
      (w.graph (.single obs)).toByteGraph.readsByte rd byte → wid < rd)
    (hread_val : ∀ rd byte v, (w.graph (.single obs)).toByteGraph.reads rd byte v →
      (w.graph (.single obs)).toByteGraph.sourceValue byte
        (match uniqueWriter byte with | none => .initial | some wid => .event wid) v) :
    CandidateConstraints (.single obs) w := by
  let g := w.graph (.single obs)
  have hrf_eq : ∀ byte src rd, g.toByteGraph.rf byte src rd ↔
      g.toByteGraph.readsByte rd byte ∧
      src = match uniqueWriter byte with | none => .initial | some wid => .event wid := hrf_def
  have hco_eq : ∀ byte a b, g.toByteGraph.co byte a b ↔
      ∃ wid, uniqueWriter byte = some wid ∧ a = .initial ∧ b = .event wid := hco_def
  have hrf_ev_fwd : ∀ byte x y, g.rf byte (.event x) y → x < y := by
    intro byte x y hrf
    obtain ⟨hrb, hsrc⟩ := (hrf_eq byte (.event x) y).mp hrf
    cases hu : uniqueWriter byte with
    | none => rw [hu] at hsrc; cases hsrc
    | some wid =>
      rw [hu] at hsrc; cases hsrc
      exact hrf_fwd byte x y hu hrb
  have hcause_fwd : ∀ byte x y, w.cause (.single obs) byte x y → x < y :=
    plain_cause_forward_relacq g hplain hsc_empty hpo_fwd hcomp_fwd hrf_ev_fwd w.barriers w.mbarriers
  have hno_fr : ∀ byte x y, ¬ g.toByteGraph.fr byte x y := by
    rintro byte x y ⟨src, hrf, hco⟩
    obtain ⟨_, hsrc⟩ := (hrf_eq byte src x).mp hrf
    obtain ⟨wid, hu, rfl, _⟩ := (hco_eq byte src (.event y)).mp hco
    rw [hu] at hsrc; cases hsrc
  have hco_struct : g.toByteGraph.CoherenceStructure := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro byte s h; obtain ⟨_, _, h1, h2⟩ := (hco_eq byte s s).mp h; rw [h1] at h2; cases h2
    · intro byte a b c h1 h2
      obtain ⟨_, _, _, hb1⟩ := (hco_eq byte a b).mp h1
      obtain ⟨_, _, hb2, _⟩ := (hco_eq byte b c).mp h2
      rw [hb1] at hb2; cases hb2
    · intro byte a b h
      obtain ⟨wid, hu, rfl, rfl⟩ := (hco_eq byte a b).mp h
      exact ⟨⟨g.toByteGraph.initial byte, rfl⟩, hwriter_exists byte wid hu⟩
    · intro byte wid v hw
      exact (hco_eq byte .initial (.event wid)).mpr ⟨wid, hunique_write wid byte v hw, rfl, rfl⟩
  have hsc_struct : g.SCStructure := by
    refine ⟨?_, fun x y h => False.elim (hsc_empty x y h), fun x y _ hx _ _ => ?_⟩
    · intro x h
      have hfalse : ∀ a b, Rel.TC g.sc a b → False := by
        intro a b htc; induction htc with
        | edge h => exact hsc_empty _ _ h
        | tail _ h _ => exact hsc_empty _ _ h
      exact hfalse x x h
    · obtain ⟨e, he, hsf⟩ := hx; exact False.elim (hno_sc x e he hsf)
  have hsrc_ex : ∀ byte, g.toByteGraph.sourceExists byte
      (match uniqueWriter byte with | none => .initial | some wid => .event wid) := by
    intro byte
    cases hu : uniqueWriter byte with
    | none => exact ⟨g.toByteGraph.initial byte, rfl⟩
    | some wid => exact hwriter_exists byte wid hu
  have hmem : g.toByteGraph.MemoryAxioms g.po (w.cause (.single obs)) := by
    intro _
    refine
      { sources := fun rd byte hrb _ =>
          ⟨match uniqueWriter byte with | none => .initial | some wid => .event wid,
           hsrc_ex byte, (hrf_eq byte _ rd).mpr ⟨hrb, rfl⟩,
           fun t ht => ((hrf_eq byte t rd).mp ht).2⟩
        values := fun rd byte s v hr _ hrf => by
          obtain ⟨_, rfl⟩ := (hrf_eq byte s rd).mp hrf
          exact hread_val rd byte v hr
        coherenceStructure := hco_struct
        coherenceComparability := fun byte x y vx vy hne hwx hwy _ => by
          have h1 := hunique_write x byte vx hwx
          have h2 := hunique_write y byte vy hwy
          exact False.elim (hne (Option.some.inj (h1.symm.trans h2)))
        coherenceRaces := by
          intro byte x y _
          refine ⟨fun hco => ?_, fun hco => ?_⟩
          · obtain ⟨_, _, hini, _⟩ := (hco_eq byte (.event x) (.event y)).mp hco; cases hini
          · obtain ⟨_, _, hini, _⟩ := (hco_eq byte (.event y) (.event x)).mp hco; cases hini
        coherence := fun x y byte vx vy hwx hwy hc => by
          have h1 := hunique_write x byte vx hwx
          have h2 := hunique_write y byte vy hwy
          have heq := Option.some.inj (h1.symm.trans h2)
          subst heq
          exact False.elim (Nat.lt_irrefl x (hcause_fwd byte x x hc))
        scPerLocation := fun slice _ x htc => by
          have hlt : ∀ a b, Rel.TC (Rel.restrict (Rel.union g.po (Rel.inter (g.toByteGraph.strong g.po)
              g.toByteGraph.communication)) slice) a b → a < b := by
            intro a b h
            induction h with
            | edge h =>
              rcases h.2.1 with hpo | ⟨_, ⟨byte, hrf | hco | ⟨_, hfr⟩⟩⟩
              · exact hpo_fwd _ _ hpo
              · exact hrf_ev_fwd byte _ _ hrf
              · obtain ⟨_, _, hini, _⟩ := (hco_eq byte _ _).mp hco; cases hini
              · exact False.elim (hno_fr byte _ _ hfr)
            | tail _ h ih =>
              apply Nat.lt_trans ih
              rcases h.2.1 with hpo | ⟨_, ⟨byte, hrf | hco | ⟨_, hfr⟩⟩⟩
              · exact hpo_fwd _ _ hpo
              · exact hrf_ev_fwd byte _ _ hrf
              · obtain ⟨_, _, hini, _⟩ := (hco_eq byte _ _).mp hco; cases hini
              · exact False.elim (hno_fr byte _ _ hfr)
          exact Nat.lt_irrefl x (hlt x x htc)
        readBeforeWrite := fun rd wid byte _ _ hc hrf => by
          have h1 := hcause_fwd byte rd wid hc
          have h2 := hrf_ev_fwd byte wid rd hrf
          omega
        writeBeforeRead := fun wid rd byte src _ _ _ _ hco hrf => by
          obtain ⟨_, hsrc⟩ := (hrf_eq byte src rd).mp hrf
          obtain ⟨w', hu, rfl, _⟩ := (hco_eq byte src (.event wid)).mp hco
          rw [hu] at hsrc; cases hsrc
        singleCopy := fun rd wid b c src _ _ _ _ hco hrfc => by
          obtain ⟨_, hsrc⟩ := (hrf_eq c src rd).mp hrfc
          obtain ⟨w', hu, rfl, _⟩ := (hco_eq c src (.event wid)).mp hco
          rw [hu] at hsrc; cases hsrc
        rmw := fun a _ _ _ _ hrmw => False.elim (hno_rmw a hrmw) }
  refine
    { hardwarePlacement := ExecutionGraph.placement_rules_of_no_reads _ _ _
        (ExecutionGraph.PlainEvents.no_placementRead g hplain)
      faultFree := ExecutionCandidate.complete_faultFree _ hcomplete
      ownership := hown
      programPoints := hpp_unique
      asyncIdentities := ExecutionGraph.PlainEvents.async_identities g hplain
      asyncSlots := ExecutionGraph.PlainEvents.async_origins_unique g hplain
      readsFromEndpoints := fun byte src rd h => by
        obtain ⟨hrb, rfl⟩ := (hrf_eq byte src rd).mp h
        exact ⟨hrb, hsrc_ex byte⟩
      coherenceEndpoints := fun byte a b h => hco_struct.2.2.1 byte a b h
      scStructure := hsc_struct
      proxyFenceForms := fun id pt f h => by
        change g.proxyFence? id = some (pt, f) at h
        rw [ExecutionGraph.PlainEvents.no_proxyFence g hplain] at h; cases h
      fullBarrierArrivals := fun id pt u h => by
        change g.barrierArrival? id = some (pt, u) at h
        rw [ExecutionGraph.PlainEvents.no_barrierArrival g hplain] at h; cases h
      fullBarrierReturns := fun id pt u h => by
        change g.barrierReturn? id = some (pt, u) at h
        rw [ExecutionGraph.PlainEvents.no_barrierReturn g hplain] at h; cases h
      barriers := ExecutionGraph.PlainEvents.barriers g hplain K.geometry w.barriers
      mbarriers := by rw [hmbar]; exact ExecutionGraph.PlainEvents.mbarriers g hplain
      mbarrierSerialization := by rw [hmbar]; exact ExecutionGraph.empty_mbarrier_serialization (w.base (.single obs))
      bulkCompletion := ExecutionGraph.PlainEvents.bulk_completion g hplain
      copyMBarrierCompletion := by rw [hmbar]; exact ExecutionGraph.PlainEvents.copy_mbarrier_completion g hplain
      shuffles := ExecutionGraph.PlainEvents.shuffles g hplain K.geometry w.shuffles
      mma := ExecutionGraph.PlainEvents.mma g hplain K.geometry w.mma
      ldMatrix := ExecutionGraph.PlainEvents.ldMatrix g hplain K.geometry w.ldMatrix
      wgmma := ExecutionGraph.PlainEvents.wgmma g hplain obs.execution w.wgmma
        w.wgmmaControls (w.cause (.single obs))
      memory := hmem }

end Cutlass.Bug0018PipelineTail
