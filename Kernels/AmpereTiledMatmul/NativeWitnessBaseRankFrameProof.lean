import Kernels.AmpereTiledMatmul.NativeWitnessBarrierRankFrameProof
import Kernels.AmpereTiledMatmul.NativeWitnessCopyWaitRankFrameProof
import Kernels.AmpereTiledMatmul.WitnessBaseRankProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
open ExecutionGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every actual base generator is checked, including the unrestricted
asyncIssueOrder and groupCompletionOrder of the integrated model. -/
theorem actual_copy_aware_base_key_forward (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (matching : MBarrierMatching) (first second : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co (fun _ _=>False)).copyAwareBaseCausality (sourceBarrierMatching (observed p profile initial a b pre larger domain bytes)) matching first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co (fun _ _=>False)
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
  have step : ∀ x y,g.po x y ∨
      g.copyAwareOrder (sourceBarrierMatching e) matching x y →
      witnessEventKey p e x<witnessEventKey p e y := by
    intro x y edge
    rcases edge with po|ordinary|release|barrier|issue|readWrite|complete
    · exact actual_po_key_forward p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False) x y po
    · rcases ordinary with sc|barrier|release|api
      · exact False.elim sc
      · exact actual_barrier_key_forward p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False) x y barrier
      · exact False.elim (SourceGraphForms.no_acquire_release g forms x y release)
      · exact actual_completion_key_forward p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False) x y api
    · exact False.elim (SourceGraphForms.no_copy_acquire_release g forms matching x y release)
    · exact False.elim (SourceGraphForms.no_mbarrier_phase g forms matching x y barrier)
    · exact actual_async_effect_key_forward p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False) x y issue.1
    · exact actual_copy_read_write_key_forward p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False) x y readWrite
    · exact actual_group_completion_key_forward p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False) x y complete
  change Rel.TC _ first second at ordered
  induction ordered with
  | edge edge=>exact step _ _ edge
  | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)

theorem actual_wgmma_base_key_forward (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (matching : MBarrierMatching) (first second : Nat)
    (ordered : ((observed p profile initial a b pre larger domain bytes).toGraph rf co (fun _ _=>False)).wgmmaAwareBaseCausality (sourceBarrierMatching (observed p profile initial a b pre larger domain bytes)) matching first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=e.toGraph rf co (fun _ _=>False)
  have forms : SourceGraphForms g:=observed_graph_forms p profile initial a b pre larger extension domain bytes rf co (fun _ _=>False)
  have step : ∀ x y,g.copyAwareBaseCausality (sourceBarrierMatching e) matching x y ∨
      g.wgmmaProxyFenceOrder x y → witnessEventKey p e x<witnessEventKey p e y := by
    intro x y edge
    rcases edge with base|fence
    · exact actual_copy_aware_base_key_forward p profile initial a b pre larger extension domain bytes rf co matching x y base
    · obtain ⟨_,event,record,_,_,_,found,kind,_⟩:=fence
      exact False.elim (SourceGraphForms.no_proxy_kind g forms x event record found kind)
  change Rel.TC _ first second at ordered
  induction ordered with
  | edge edge=>exact step _ _ edge
  | tail _ edge ih=>exact Nat.lt_trans ih (step _ _ edge)

#print axioms actual_copy_aware_base_key_forward
#print axioms actual_wgmma_base_key_forward
end AmpereTiledMatmul.NativeWitness
