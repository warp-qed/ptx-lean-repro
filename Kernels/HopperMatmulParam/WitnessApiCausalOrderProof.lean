import Kernels.HopperMatmulParam.WitnessAsyncCausalOrderProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_source_key_epoch_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (instruction phase : Nat) (asynchronous : Bool) :
    (matrixSourceClockKey p profile initial a b pre thread instruction phase asynchronous).1 ≤
      1+p.slices.toNat := by
  change instructionEpoch _ _ _ ≤ _
  unfold instructionEpoch
  exact Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_of_eq (matrix_cta_clocks_length p profile initial a b pre thread))

theorem matrix_source_zero_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) :
    matrixSourceClockKey p profile initial a b pre thread 0 0 false =
      (0,-((firstBarrierSteps p thread+1 : Nat) : Int),0,0) := by
  simp [matrixSourceClockKey,instructionEpoch,matrixCtaClocks]

theorem matrix_start_before_source_zero
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) :
    MatrixClockKey.Before (0,-100,0,0)
      (matrixSourceClockKey p profile initial a b pre thread 0 0 false) := by
  rw [matrix_source_zero_key]
  refine Or.inr ⟨rfl,Or.inl ?_⟩
  change (-100 : Int) < -((firstBarrierSteps p thread+1 : Nat) : Int)
  unfold firstBarrierSteps
  split_ifs <;> norm_num

/-- All four EXISTING API completion generators respect the same proof key.
API synchronization includes asynchronous agents; no observer premise or
observer value proof is added by this ordering argument. -/
theorem matrix_api_completion_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph (matrixObserved p profile initial a b pre)).completionSW first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  rcases edge with ⟨aEvent,bEvent,point,launch,firstHere,lastHere,firstOrigin,firstKind,lastOrigin,lastKind,sameLaunch⟩ |
      ⟨aEvent,bEvent,launch,address,firstHere,lastHere,firstOrigin,firstKind,lastOrigin,memory⟩ |
      ⟨aEvent,bEvent,point,launch,firstHere,lastHere,firstOrigin,firstKind,lastOrigin,lastKind,sameLaunch⟩ |
      ⟨aEvent,bEvent,thread,instruction,agent,slot,launch,firstHere,lastHere,firstOrigin,lastOrigin,lastKind,sameLaunch⟩
  · have endKey : matrixGraphClockKey p profile initial a b pre w last =
        (p.slices.toNat+2,0,0,0) := by
      simp only [matrixGraphClockKey,lastHere,matrixEventClockKey,lastOrigin,lastKind,matrixOriginClockKey]
    rw [matrix_graph_clock_key_program p profile initial a b pre w first aEvent point firstHere firstOrigin,endKey]
    apply Or.inl
    have bound := matrix_source_key_epoch_bound p profile initial a b pre
      (matrixOwnerCoord p point.thread) point.instruction point.phase false
    change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p point.thread)
      point.instruction point.phase false).1 < _
    omega
  · have endKey : matrixGraphClockKey p profile initial a b pre w first =
        (p.slices.toNat+2,0,0,0) := by
      simp only [matrixGraphClockKey,firstHere,matrixEventClockKey,firstOrigin,firstKind,matrixOriginClockKey]
    have observerKey : matrixGraphClockKey p profile initial a b pre w last =
        (p.slices.toNat+3,0,0,0) := by
      simp only [matrixGraphClockKey,lastHere,matrixEventClockKey,lastOrigin,matrixOriginClockKey]
    rw [endKey,observerKey]
    exact Or.inl (by dsimp only; omega)
  · have startKey : matrixGraphClockKey p profile initial a b pre w first = (0,-100,0,0) := by
      simp only [matrixGraphClockKey,firstHere,matrixEventClockKey,firstOrigin,firstKind]
    have forms := graph_source_event_form p profile initial a b pre
      (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre)
      w last bEvent lastHere
    rw [SourceEventForm,lastKind] at forms
    obtain ⟨actual,origin,instruction,phase⟩ := forms
    rw [startKey,matrix_graph_clock_key_program p profile initial a b pre w last bEvent point lastHere lastOrigin]
    change MatrixClockKey.Before (0,-100,0,0)
      (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p point.thread)
        point.instruction point.phase false)
    have pointEq := EventOrigin.program.inj (lastOrigin.symm.trans origin)
    have instructionZero : point.instruction = 0 := by rw [pointEq]; exact instruction
    have phaseZero : point.phase = 0 := by rw [pointEq]; exact phase
    rw [instructionZero,phaseZero]
    exact matrix_start_before_source_zero p profile initial a b pre (matrixOwnerCoord p point.thread)
  · have endKey : matrixGraphClockKey p profile initial a b pre w last =
        (p.slices.toNat+2,0,0,0) := by
      simp only [matrixGraphClockKey,lastHere,matrixEventClockKey,lastOrigin,lastKind,matrixOriginClockKey]
    rw [matrix_graph_clock_key_async p profile initial a b pre w first aEvent thread instruction agent slot firstHere firstOrigin,endKey]
    apply Or.inl
    have bound := matrix_source_key_epoch_bound p profile initial a b pre
      (matrixOwnerCoord p thread) instruction 0 true
    omega

#print axioms matrix_source_key_epoch_bound
#print axioms matrix_source_zero_key
#print axioms matrix_api_completion_clock_key
end HopperMatmulParam.Witness
