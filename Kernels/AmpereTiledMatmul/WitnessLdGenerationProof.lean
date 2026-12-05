import Kernels.AmpereTiledMatmul.WitnessLdSourceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem ld_index_injective (firstSlice secondSlice : Nat) (firstSide secondSide : Bool)
    (same : 2*firstSlice+(if firstSide then 1 else 0)=
      2*secondSlice+(if secondSide then 1 else 0)) :
    firstSlice=secondSlice ∧ firstSide=secondSide := by
  cases firstSide <;> cases secondSide <;> simp_all <;> omega

theorem ld_clock_order (firstSlice secondSlice : Nat) (firstSide secondSide : Bool)
    (ordered : (if firstSide then 84 else 83)+15*firstSlice<
      (if secondSide then 84 else 83)+15*secondSlice) :
    2*firstSlice+(if firstSide then 1 else 0)<2*secondSlice+(if secondSide then 1 else 0) := by
  cases firstSide <;> cases secondSide <;> simp_all <;> omega

theorem graph_ld_matching_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat) (firstPoint secondPoint : ProgramPoint)
    (firstRecord secondRecord : LdMatrixRecord)
    (firstHere : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? first=
      some (firstPoint,firstRecord))
    (secondHere : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? second=
      some (secondPoint,secondRecord))
    (sameThread : firstPoint.thread=secondPoint.thread)
    (sameGeneration : (sourceLdMatching (observed p profile initial a b pre)).generation first=
      (sourceLdMatching (observed p profile initial a b pre)).generation second) : first=second := by
  let e:=observed p profile initial a b pre
  obtain ⟨firstThread,firstActive,firstSlice,firstSide,firstEq⟩:=
    graph_ld_source_point p profile initial a b pre rf co sc first firstPoint firstRecord firstHere
  obtain ⟨secondThread,secondActive,secondSlice,secondSide,secondEq⟩:=
    graph_ld_source_point p profile initial a b pre rf co sc second secondPoint secondRecord secondHere
  have firstGeneration:=source_ld_generation e rf co sc first firstPoint firstRecord firstSlice.val firstSide
    firstHere (by rw [firstEq];rfl)
  have secondGeneration:=source_ld_generation e rf co sc second secondPoint secondRecord secondSlice.val secondSide
    secondHere (by rw [secondEq];rfl)
  have numeric : 2*firstSlice.val+(if firstSide then 1 else 0)=
      2*secondSlice.val+(if secondSide then 1 else 0):=
    firstGeneration.symm.trans (sameGeneration.trans secondGeneration)
  obtain ⟨sliceEq,sideEq⟩:=ld_index_injective firstSlice.val secondSlice.val firstSide secondSide numeric
  have threadEq : (geometry p).threadId firstThread=(geometry p).threadId secondThread:=by
    simpa only [firstEq,secondEq,sourceLdPoint] using sameThread
  have pointEq : firstPoint=secondPoint:=by
    rw [firstEq,secondEq]
    simp only [sourceLdPoint,threadEq,sliceEq,sideEq]
  rw [← pointEq] at secondHere
  exact ld_id_unique_of_projection _ (observed_ld_projection_nodup p profile initial a b pre)
    first second firstPoint firstRecord secondRecord firstHere secondHere

theorem graph_ld_generation_order (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first second : Nat) (firstPoint secondPoint : ProgramPoint)
    (firstRecord secondRecord : LdMatrixRecord)
    (firstHere : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? first=
      some (firstPoint,firstRecord))
    (secondHere : ((observed p profile initial a b pre).toGraph rf co sc).ldMatrix? second=
      some (secondPoint,secondRecord))
    (ordered : ((observed p profile initial a b pre).toGraph rf co sc).po first second) :
    (sourceLdMatching (observed p profile initial a b pre)).generation first<
      (sourceLdMatching (observed p profile initial a b pre)).generation second := by
  let e:=observed p profile initial a b pre
  obtain ⟨firstThread,firstActive,firstSlice,firstSide,firstEq⟩:=
    graph_ld_source_point p profile initial a b pre rf co sc first firstPoint firstRecord firstHere
  obtain ⟨secondThread,secondActive,secondSlice,secondSide,secondEq⟩:=
    graph_ld_source_point p profile initial a b pre rf co sc second secondPoint secondRecord secondHere
  have firstGeneration:=source_ld_generation e rf co sc first firstPoint firstRecord firstSlice.val firstSide
    firstHere (by rw [firstEq];rfl)
  have secondGeneration:=source_ld_generation e rf co sc second secondPoint secondRecord secondSlice.val secondSide
    secondHere (by rw [secondEq];rfl)
  obtain ⟨px,py,pxHere,pyHere,relation⟩:=ordered
  have pxEq : px=firstPoint:=Option.some.inj
    (pxHere.symm.trans (ld_program_point (e.toGraph rf co sc) first firstPoint firstRecord firstHere))
  have pyEq : py=secondPoint:=Option.some.inj
    (pyHere.symm.trans (ld_program_point (e.toGraph rf co sc) second secondPoint secondRecord secondHere))
  rw [pxEq,pyEq,firstEq,secondEq] at relation
  simp only [ProgramPoint.before,sourceLdPoint] at relation
  have clock : (if firstSide then 84 else 83)+15*firstSlice.val<
      (if secondSide then 84 else 83)+15*secondSlice.val:=by omega
  change (sourceLdMatching e).generation first<(sourceLdMatching e).generation second
  rw [firstGeneration,secondGeneration]
  exact ld_clock_order firstSlice.val secondSlice.val firstSide secondSide clock

#print axioms graph_ld_matching_unique
#print axioms graph_ld_generation_order
end AmpereTiledMatmul.Witness
