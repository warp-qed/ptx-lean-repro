import Kernels.AmpereTiledMatmul.NativeWitnessBaseRankFrameProof
import Kernels.AmpereTiledMatmul.WitnessProxyRankProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
open ExecutionGraph
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The full computed model causality, including observation prefixes,
strictly advances on this one actual ranked RF/co witness. -/
theorem actual_ranked_cause_key_forward (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout) (bytes : PhysicalByte → SymbolicByte)
    (byte : PhysicalByte) (first second : Nat)
    (ordered : (rankedWitness p (observed p profile initial a b pre larger domain bytes)).cause
      (observed p profile initial a b pre larger domain bytes) byte first second) :
    witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  let e:=observed p profile initial a b pre larger domain bytes
  let g:=rankedGraph p e
  let w:=rankedWitness p e
  let key:=witnessEventKey p e
  have forms : SourceGraphForms g:=
    observed_graph_forms p profile initial a b pre larger extension domain bytes (rankedRf p e) (rankedCo p e) (fun _ _=>False)
  have proxyForward : ∀ x y,g.wgmmaAwareProxyPreserved w.barriers w.mbarriers byte x y → key x<key y:=by
    intro x y path
    apply SourceGraphForms.proxy_key_forward g forms (g.wgmmaAwareBaseCausality w.barriers w.mbarriers) key
    · intro u v edge
      exact actual_wgmma_base_key_forward p profile initial a b pre larger extension domain bytes
        (rankedRf p e) (rankedCo p e) w.mbarriers u v edge
    · intro u v edge
      exact actual_completion_key_forward p profile initial a b pre larger extension domain bytes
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

#print axioms actual_ranked_cause_key_forward
end AmpereTiledMatmul.NativeWitness
