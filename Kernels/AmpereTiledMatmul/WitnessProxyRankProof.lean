import Kernels.AmpereTiledMatmul.WitnessBaseRankProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open ExecutionGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem SourceGraphForms.proxy_generic (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (id : Nat) (proxy : Proxy) (actual : g.memoryProxy id proxy) :
    proxy=.generic := by
  obtain ⟨operation,found,same⟩:=actual
  exact same.symm.trans (SourceGraphForms.memory_shape g forms id operation found).1

theorem SourceGraphForms.wait_family (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (id : Nat) (point : ProgramPoint) (record : AsyncWait)
    (found : g.asyncWait? id=some (point,record)) : record.family=.copy := by
  cases he : g.event? id with
  | none=>simp [ExecutionGraph.asyncWait?,he] at found
  | some event=>
    have hp:=forms id event he
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;>
      simp_all [SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,ExecutionGraph.asyncWait?]

theorem SourceGraphForms.no_bulk_acquire (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (matching : MBarrierMatching) (effect wait : Nat) :
    ¬g.bulkAcquiringCompletion matching effect wait := by
  rintro ⟨_,record,_,_,_,_,found,_⟩
  rw [SourceGraphForms.no_mbarrier g forms wait] at found
  cases found

theorem SourceGraphForms.no_copy_mbarrier_acquire (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (matching : MBarrierMatching) (effect wait : Nat) :
    ¬g.copyMBarrierAcquiringCompletion matching effect wait := by
  rintro ⟨_,_,_,record,_,_,_,_,found,_⟩
  rw [SourceGraphForms.no_mbarrier g forms wait] at found
  cases found

theorem SourceGraphForms.no_tma_descriptor_acquire (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (matching : MBarrierMatching) (effect wait : Nat) :
    ¬g.tmaDescriptorAcquiringCompletion matching effect wait := by
  rintro ⟨_,record,_,_,_,found,_⟩
  rw [SourceGraphForms.no_mbarrier g forms wait] at found
  cases found

/-- Actual instruction inventory eliminates unused completion alternatives.
The cp.async waits remain present and their real base-order edges remain. -/
theorem SourceGraphForms.wgmma_proxy_iff_base (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (first second : Nat) :
    g.wgmmaAwareProxyPreserved barriers matching byte first second ↔
      g.proxyPreservedBaseFor (g.wgmmaAwareBaseCausality barriers matching) byte first second := by
  constructor
  · rintro (base|bulk|group|copy|bulkWg|copyWg|wg|descriptor)
    · exact base
    · obtain ⟨wait,_,_,acquired,_⟩:=bulk
      exact False.elim (SourceGraphForms.no_bulk_acquire g forms matching first wait acquired)
    · obtain ⟨wait,point,record,_,_,found,family,_⟩:=group
      rw [SourceGraphForms.wait_family g forms wait point record found] at family
      cases family
    · obtain ⟨wait,_,_,acquired,_⟩:=copy
      exact False.elim (SourceGraphForms.no_copy_mbarrier_acquire g forms matching first wait acquired)
    · obtain ⟨wait,_,_,_,acquired,_⟩:=bulkWg
      exact False.elim (SourceGraphForms.no_bulk_acquire g forms matching first wait acquired)
    · obtain ⟨wait,_,_,_,_,acquired,_⟩:=copyWg
      exact False.elim (SourceGraphForms.no_copy_mbarrier_acquire g forms matching first wait acquired)
    · obtain ⟨_,wait,point,record,_,_,_,found,family,_⟩:=wg
      rw [SourceGraphForms.wait_family g forms wait point record found] at family
      cases family
    · obtain ⟨wait,_,_,acquired,_⟩:=descriptor
      exact False.elim (SourceGraphForms.no_tma_descriptor_acquire g forms matching first wait acquired)
  · exact Or.inl

theorem SourceGraphForms.proxy_key_forward (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (base : Rel Nat) (key : Nat → Nat)
    (baseForward : ∀ x y,base x y → key x<key y)
    (apiForward : ∀ x y,g.completionSW x y → key x<key y)
    (byte : PhysicalByte) (first second : Nat)
    (ordered : g.proxyPreservedBaseFor base byte first second) : key first<key second := by
  have legForward : ∀ x y ax ay,g.genericProxyLeg base x y ax ay → key x<key y := by
    intro x y ax ay path
    rcases path with ⟨_,edge⟩|⟨middle,_,_,_,before,after⟩
    · exact baseForward x y edge
    · exact Nat.lt_trans (baseForward x middle before) (baseForward middle y after)
  rcases ordered with bidirectional|completion
  · rcases bidirectional with direct|directional
    · obtain ⟨_,_,_,_,_,_,_,_,path⟩:=direct
      rcases path with ⟨_,_,_,edge⟩|⟨_,_,_,edge⟩|⟨_,middle,bridge,leg⟩|
        ⟨_,middle,bridge,leg⟩|⟨middle,last,left,right,leg⟩
      · exact baseForward first second edge
      · exact baseForward first second edge
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,edge⟩:=bridge
        exact Nat.lt_trans (baseForward first middle edge) (legForward _ _ _ _ leg)
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,edge⟩:=bridge
        exact Nat.lt_trans (legForward _ _ _ _ leg) (baseForward middle second edge)
      · obtain ⟨_,_,_,_,_,_,_,_,_,_,before⟩:=left
        obtain ⟨_,_,_,_,_,_,_,_,_,_,after⟩:=right
        exact Nat.lt_trans (baseForward first middle before)
          (Nat.lt_trans (legForward _ _ _ _ leg) (baseForward last second after))
    · obtain ⟨_,_,_,_,_,_,_,nonGeneric,_⟩:=directional
      have impossible:=SourceGraphForms.proxy_generic g forms second .tensormap nonGeneric
      cases impossible
  · obtain ⟨_,_,_,_,left,right,_,_,_,_,_,before,edge,after⟩:=completion
    have leftKey : key first≤key left:=by
      rcases before with same|edge
      · exact Nat.le_of_eq (congrArg key same)
      · exact Nat.le_of_lt (baseForward first left edge)
    have rightKey : key right≤key second:=by
      rcases after with same|edge
      · exact Nat.le_of_eq (congrArg key same)
      · exact Nat.le_of_lt (baseForward right second edge)
    exact lt_of_le_of_lt leftKey (lt_of_lt_of_le (apiForward left right edge) rightKey)

/-- The full computed model causality, including observation prefixes,
strictly advances on this one actual ranked RF/co witness. -/
theorem ranked_cause_key_forward (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (byte : PhysicalByte) (first second : Nat)
    (ordered : (rankedWitness p (observed p profile initial a b pre)).cause
      (observed p profile initial a b pre) byte first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  let e:=observed p profile initial a b pre
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  let key:=witnessEventKey p e
  have forms : SourceGraphForms g:=
    observed_graph_forms p profile initial a b pre (rankedRf p e) (rankedCo p e) (fun _ _=>False)
  have proxyForward : ∀ x y,g.wgmmaAwareProxyPreserved w.barriers w.mbarriers byte x y → key x<key y:=by
    intro x y path
    apply SourceGraphForms.proxy_key_forward g forms (g.wgmmaAwareBaseCausality w.barriers w.mbarriers) key
    · intro u v edge
      exact observed_wgmma_base_key_forward p profile initial a b pre
        (rankedRf p e) (rankedCo p e) w.mbarriers u v edge
    · intro u v edge
      exact observed_completion_key_forward p profile initial a b pre
        (rankedRf p e) (rankedCo p e) (fun _ _=>False) u v edge
    · exact (SourceGraphForms.wgmma_proxy_iff_base g forms w.barriers w.mbarriers byte x y).mp path
  change g.wgmmaAwareCause w.barriers w.mbarriers byte first second at ordered
  rcases ordered with direct|⟨middle,observation,preserved⟩
  · exact proxyForward first second direct
  · have obsKey : key first<key middle:=by
      cases observation with
      | direct _ source=>
        obtain ⟨sourceByte,edge⟩:=source
        exact ranked_rf_key_forward p e sourceByte first middle edge
      | throughRMW _ actual _=>
        exact False.elim (SourceGraphForms.no_rmw g forms _ actual)
    exact Nat.lt_trans obsKey (proxyForward middle second preserved)

#print axioms SourceGraphForms.wgmma_proxy_iff_base
#print axioms ranked_cause_key_forward
end AmpereTiledMatmul.Witness
