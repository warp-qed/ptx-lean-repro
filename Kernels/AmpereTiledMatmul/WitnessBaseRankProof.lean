import Kernels.AmpereTiledMatmul.WitnessCopyWaitRankProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open ExecutionGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem SourceGraphForms.no_release_fence (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (id : Nat) (event : Event SymbolicByte)
    (found : g.event? id=some event) : ¬event.releaseFence := by
  rintro ⟨sem,scope,kind,release⟩
  have absent:=SourceGraphForms.no_release g forms id event found
  simp [Event.hasRelease,kind,release] at absent

theorem SourceGraphForms.no_ordinary_release (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (first write : Nat) : ¬g.ordinaryReleasePattern first write := by
  rintro (⟨_,_,event,found,released⟩|⟨_,_,fenced|⟨_,event,_,_,found,_,_,released⟩⟩)
  · rw [SourceGraphForms.no_release g forms first event found] at released
    cases released
  · obtain ⟨event,found,fence⟩:=fenced
    exact SourceGraphForms.no_release_fence g forms first event found fence
  · rw [SourceGraphForms.no_release g forms first event found] at released
    cases released

theorem SourceGraphForms.no_async_release (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (first write : Nat) : ¬g.asyncReleasePattern first write := by
  rintro ⟨_,event,_,_,_,found,fenced⟩
  exact SourceGraphForms.no_release_fence g forms first event found fenced

theorem SourceGraphForms.no_acquire_release (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (first last : Nat) : ¬g.acquireReleaseSW first last := by
  rintro ⟨write,_,released,_⟩
  exact SourceGraphForms.no_ordinary_release g forms first write released

theorem SourceGraphForms.no_copy_acquire_release (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (matching : MBarrierMatching) (first last : Nat) :
    ¬g.copyAwareAcquireReleaseSW matching first last := by
  rintro ⟨write,_,released,_⟩
  rcases released with ordinary|asynchronous
  · exact SourceGraphForms.no_ordinary_release g forms first write ordinary
  · exact SourceGraphForms.no_async_release g forms first write asynchronous

theorem SourceGraphForms.no_mbarrier_phase (g : ExecutionGraph SymbolicByte)
    (forms : SourceGraphForms g) (matching : MBarrierMatching) (first last : Nat) :
    ¬g.mbarrierPhaseSW matching first last := by
  rintro ⟨_,_,_,record,_,_,_,_,_,_,found,_⟩
  rw [SourceGraphForms.no_mbarrier g forms first] at found
  cases found

/-- Every actual base generator is checked, including the unrestricted
asyncIssueOrder and groupCompletionOrder of the integrated model. -/
theorem observed_copy_aware_base_key_forward (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (matching : MBarrierMatching) (first second : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co (fun _ _=>False)).copyAwareBaseCausality (sourceBarrierMatching (observed p profile initial a b pre)) matching first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co (fun _ _=>False)
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre rf co (fun _ _=>False)
  have step : ∀ x y,g.po x y ∨
      g.copyAwareOrder (sourceBarrierMatching e) matching x y →
      witnessEventKey p e x<witnessEventKey p e y := by
    intro x y edge
    rcases edge with po|ordinary|release|barrier|issue|readWrite|complete
    · exact observed_po_key_forward p profile initial a b pre rf co (fun _ _=>False) x y po
    · rcases ordinary with sc|barrier|release|api
      · exact False.elim sc
      · exact observed_barrier_key_forward p profile initial a b pre rf co (fun _ _=>False) x y barrier
      · exact False.elim (SourceGraphForms.no_acquire_release g forms x y release)
      · exact observed_completion_key_forward p profile initial a b pre rf co (fun _ _=>False) x y api
    · exact False.elim (SourceGraphForms.no_copy_acquire_release g forms matching x y release)
    · exact False.elim (SourceGraphForms.no_mbarrier_phase g forms matching x y barrier)
    · exact observed_async_effect_key_forward p profile initial a b pre rf co (fun _ _=>False) x y issue.1
    · exact observed_copy_read_write_key_forward p profile initial a b pre rf co (fun _ _=>False) x y readWrite
    · exact observed_group_completion_key_forward p profile initial a b pre rf co (fun _ _=>False) x y complete
  change Rel.TC _ first second at ordered
  induction ordered with
  | edge edge=>exact step _ _ edge
  | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)

theorem observed_wgmma_base_key_forward (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (matching : MBarrierMatching) (first second : Nat)
    (ordered : ((observed p profile initial a b pre).toGraph rf co (fun _ _=>False)).wgmmaAwareBaseCausality (sourceBarrierMatching (observed p profile initial a b pre)) matching first second) :
    witnessEventKey p (observed p profile initial a b pre) first<
      witnessEventKey p (observed p profile initial a b pre) second := by
  let e:=observed p profile initial a b pre
  let g:=e.toGraph rf co (fun _ _=>False)
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre rf co (fun _ _=>False)
  have step : ∀ x y,g.copyAwareBaseCausality (sourceBarrierMatching e) matching x y ∨
      g.wgmmaProxyFenceOrder x y → witnessEventKey p e x<witnessEventKey p e y := by
    intro x y edge
    rcases edge with base|fence
    · exact observed_copy_aware_base_key_forward p profile initial a b pre rf co matching x y base
    · obtain ⟨_,event,record,_,_,_,found,kind,_⟩:=fence
      exact False.elim (SourceGraphForms.no_proxy_kind g forms x event record found kind)
  change Rel.TC _ first second at ordered
  induction ordered with
  | edge edge=>exact step _ _ edge
  | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)

#print axioms observed_copy_aware_base_key_forward
#print axioms observed_wgmma_base_key_forward
end AmpereTiledMatmul.Witness
