import Kernels.AmpereTiledMatmul.MmaTileProductProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

noncomputable def sliceProduct (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16)
    (element : Fin 4) : ℝ :=
  realFinSum 16 (fun k=>
    aInputTile p initial a b pre thread active slice before
      (mma16816C ((geometry p).threadId thread).lane element).row k *
    bInputTile p initial a b pre thread active slice before k
      (mma16816C ((geometry p).threadId thread).lane element).column)

/-- One link of the actual accumulator history performs exactly the current
original matrix-tile product plus that lane's previous accumulator. -/
theorem mma_link_step_original_tile (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (old next : Fin 4 → ℝ)
    (link : MmaLink p profile initial e w thread (75+15*slice) old next) :
    ∀ element,next element=sliceProduct p initial a b pre thread active slice before element+old element := by
  obtain ⟨input,output,d,id,group,runInput,runOutput,valid,accumulator,result,actual,matched,_⟩:=link
  have inputTime : 75+15*slice+9=84+15*slice:=by omega
  rw [inputTime] at runInput
  obtain ⟨knownInput,knownOutput,knownData,knownId,knownRun,_,_,knownClock,_⟩:=
    consistent_actual_slice_mma_event p profile initial a b pre e consistent complete w constraints thread active slice before
  have inputEq : input=knownInput:=runInput.symm.trans knownRun
  have clock : input.instruction=85+15*slice:=(congrArg MachineState.instruction inputEq).trans knownClock
  have actualSource : (w.graph e).mma16816? id=some
      (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,d.record input mmaInstruction):=by
    simpa only [clock] using actual
  have matchedSource : (w.graph e).validMma16816Group w.mma id
      ⟨(geometry p).threadId thread,85+15*slice,0,0⟩ (d.record input mmaInstruction) group:=by
    simpa only [clock] using matched
  intro element
  have value:=actual_source_mma_result p profile initial a b pre e consistent complete w constraints thread active
    slice before id (d.record input mmaInstruction) actualSource group matchedSource element
  change d.result element=sliceProduct p initial a b pre thread active slice before element+d.accumulator element at value
  simpa only [result,accumulator] using value

#print axioms mma_link_step_original_tile
end AmpereTiledMatmul.Verification
