import Kernels.AmpereTiledMatmul.NativeWitnessProgramGraphFrameProof
import Common.Proof.Values.RankedKeyOrderRules

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Numbering key for the fixed actual program prefix; independent of any
Observer byte choice. It selects one constructive witness, not PTX order. -/
noncomputable def coreKey (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (id : Nat) : Nat :=
  (match (coreEvents p profile initial a b pre larger)[id]? with
    | some event=>witnessEventRank p event
    | none=>0)*((coreEvents p profile initial a b pre larger).length+1)+id

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (domain : GlobalObservationDomain larger.layout)
    (bytes : PhysicalByte → SymbolicByte)

theorem core_length_le_observed :
    (coreEvents p profile initial a b pre larger).length≤
      (observed p profile initial a b pre larger domain bytes).events.length := by
  rw [observed_events_eq,List.length_append]
  omega

theorem core_key_lt_iff (first second : Nat)
    (firstBound : first<(coreEvents p profile initial a b pre larger).length)
    (secondBound : second<(coreEvents p profile initial a b pre larger).length) :
    coreKey p profile initial a b pre larger first<coreKey p profile initial a b pre larger second ↔
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) first<
        witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  have lengthBound:=core_length_le_observed p profile initial a b pre larger domain bytes
  unfold coreKey witnessEventKey
  rw [core_event_lookup p profile initial a b pre larger domain bytes first firstBound,
    core_event_lookup p profile initial a b pre larger domain bytes second secondBound]
  exact ranked_key_lt_stride_invariant _ _ _ _ first second (by omega) (by omega) (by omega) (by omega)

theorem core_key_le_iff (first second : Nat)
    (firstBound : first<(coreEvents p profile initial a b pre larger).length)
    (secondBound : second<(coreEvents p profile initial a b pre larger).length) :
    coreKey p profile initial a b pre larger first≤coreKey p profile initial a b pre larger second ↔
      witnessEventKey p (observed p profile initial a b pre larger domain bytes) first≤
        witnessEventKey p (observed p profile initial a b pre larger domain bytes) second := by
  have reversed:=not_congr (core_key_lt_iff p profile initial a b pre larger domain bytes second first secondBound firstBound)
  simpa only [Nat.not_lt] using reversed

end
#print axioms core_key_lt_iff
#print axioms core_key_le_iff
end AmpereTiledMatmul.NativeWitness
