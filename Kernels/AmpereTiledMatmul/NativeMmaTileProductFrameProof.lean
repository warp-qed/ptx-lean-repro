import Kernels.AmpereTiledMatmul.NativeMmaGroupInputValueFrameProof
import Kernels.AmpereTiledMatmul.MmaTileProductProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The unchanged generic MMA result rule now yields the original input-tile
product plus this actual lane's accumulator, after real group alignment. -/
theorem actual_source_mma_result (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) (id : Nat) (record : Mma16816Record)
    (actual : (w.graph e).mma16816? id=some (⟨(geometry p).threadId thread,85+15*slice,0,0⟩,record))
    (group : Mma16816Group)
    (valid : (w.graph e).validMma16816Group w.mma id
      ⟨(geometry p).threadId thread,85+15*slice,0,0⟩ record group) :
    ∀ element : Fin 4,record.result element=
      realFinSum 16 (fun k=>
        aInputTile p initial a b pre thread active slice before (mma16816C ((geometry p).threadId thread).lane element).row k *
        bInputTile p initial a b pre thread active slice before k (mma16816C ((geometry p).threadId thread).lane element).column) +
      record.accumulator element := by
  have fragments:=matched_mma_member_input_values p profile initial a b pre larger extension e complete w constraints
    thread active slice before id record actual group valid
  have self:=mma_group_self_record (w.graph e) (geometry p) w.mma constraints.mma id _ record group actual valid
  intro element
  have value:=constraints.mma.result id _ record group actual valid element
  simpa only [mma16816Expected,
    mma16816AValue_of_fragments group.record (aInputTile p initial a b pre thread active slice before)
      (fun lane fragment=>(fragments lane).1 fragment),
    mma16816BValue_of_fragments group.record (bInputTile p initial a b pre thread active slice before)
      (fun lane fragment=>(fragments lane).2 fragment),self] using value

#print axioms actual_source_mma_result
end AmpereTiledMatmul.NativeFrame
