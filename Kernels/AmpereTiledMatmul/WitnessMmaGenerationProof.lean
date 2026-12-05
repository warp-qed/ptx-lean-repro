import Kernels.AmpereTiledMatmul.WitnessMmaHistoryProjectionProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The actual program order strictly advances the chosen witness's K
matching labels, for ANY actual MMA pair in this whole graph. -/
theorem graph_mma_generation_order (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat) (firstPoint secondPoint : ProgramPoint)
    (firstRecord secondRecord : Mma16816Record)
    (firstHere : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? first=
      some (firstPoint,firstRecord))
    (secondHere : ((observed p profile initial a b pre).toGraph rf co sc).mma16816? second=
      some (secondPoint,secondRecord))
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).po first second) :
    (sourceMmaMatching (observed p profile initial a b pre)).generation first<
      (sourceMmaMatching (observed p profile initial a b pre)).generation second := by
  let e:=observed p profile initial a b pre
  obtain ⟨firstThread,firstSlice,_,_,firstEq⟩:=
    graph_mma_slice p profile initial a b pre rf co sc first firstPoint firstRecord firstHere
  obtain ⟨secondThread,secondSlice,_,_,secondEq⟩:=
    graph_mma_slice p profile initial a b pre rf co sc second secondPoint secondRecord secondHere
  have firstClock : firstPoint.instruction=85+15*firstSlice:=by rw [firstEq]
  have secondClock : secondPoint.instruction=85+15*secondSlice:=by rw [secondEq]
  have firstGeneration:=source_mma_generation e rf co sc first firstPoint firstRecord firstSlice firstHere firstClock
  have secondGeneration:=source_mma_generation e rf co sc second secondPoint secondRecord secondSlice secondHere secondClock
  obtain ⟨px,py,pxHere,pyHere,relation⟩:=ordered
  have pxEq : px=firstPoint:=Option.some.inj
    (pxHere.symm.trans (mma_program_point (e.toGraph rf co sc) first firstPoint firstRecord firstHere))
  have pyEq : py=secondPoint:=Option.some.inj
    (pyHere.symm.trans (mma_program_point (e.toGraph rf co sc) second secondPoint secondRecord secondHere))
  rw [pxEq,pyEq,firstEq,secondEq] at relation
  simp only [ProgramPoint.before] at relation
  change (sourceMmaMatching e).generation first<(sourceMmaMatching e).generation second
  rw [firstGeneration,secondGeneration]
  omega

#print axioms graph_mma_generation_order
end AmpereTiledMatmul.Witness
