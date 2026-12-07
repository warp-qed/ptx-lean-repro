import Kernels.HopperMatmulParam.WitnessNumericalSequenceProof
import Kernels.HopperMatmulParam.WitnessGraphSharedReadOriginProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The independently recovered numerical and protocol inventories refer
to the same original source iteration. Equality follows from their actual
WGMMA issue IDs and source order, with no memory-value premise. -/
theorem matrix_issue_source_numerical
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id=
      some (point,⟨multiplySpec.n,record⟩)) :
    ∃ (thread : ThreadCoord (geometry p)) (counter : BitVec 32) (clock : Nat),
      (counter,clock)∈(matrixSourceInventory p profile initial a b pre w thread).log ∧
      point=sourceComputePoint p thread (counter,clock-3) ∧
      record.a=(matrixAnswers p initial a b thread).a counter.toNat ∧
      record.b=(matrixAnswers p initial a b thread).b counter.toNat ∧
      counter.toNat < p.slices.toNat := by
  obtain ⟨thread,tile,idEq,pointEq⟩ :=
    matrix_wgmma_actual_source p profile initial a b pre w id point multiplySpec.n record found
  obtain ⟨counter,clock,member,counterEq,sourcePoint⟩ :=
    matrix_wgmma_sequence_meta p profile initial a b pre w thread tile
  have owner : point.thread=(geometry p).threadId thread := by
    rw [←pointEq]
    exact (matrixWgmmaSequence p profile initial a b pre w thread).owner tile
  obtain ⟨numericalTile,numericalId⟩ :=
    (matrixNumericalSequence p profile initial a b pre w thread).covers id point multiplySpec.n record found owner
  have sameIndex : tile=numericalTile :=
    ExecutionGraph.WgmmaSourceSequence.same_generation_same_index
      (matrix_wgmma_group_rules p profile initial a b pre w)
      (matrixWgmmaSequence p profile initial a b pre w thread)
      (matrixNumericalSequence p profile initial a b pre w thread)
      (by constructor <;> rfl) tile numericalTile (by rw [idEq,numericalId])
  subst numericalTile
  let item := matrixNumericalItem p profile initial a b pre w thread tile
  have actual := matrix_numerical_item_actual p profile initial a b pre w thread tile
  have actualHere := actual.1
  change item.id=id at numericalId
  rw [numericalId] at actualHere
  have pair := Option.some.inj (actualHere.symm.trans found)
  have recordEq : item.record=record :=
    eq_of_heq (Sigma.mk.inj (congrArg Prod.snd pair)).2
  have itemCounter : item.counter=counter := by
    apply BitVec.eq_of_toNat_eq
    exact (matrix_numerical_item_counter p profile initial a b pre w thread tile).trans counterEq.symm
  refine ⟨thread,counter,clock,member,pointEq.symm.trans sourcePoint,?_,?_,?_⟩
  · rw [←recordEq,←itemCounter]
    exact actual.2.1
  · rw [←recordEq,←itemCounter]
    exact actual.2.2.1
  · rw [counterEq]
    exact tile.isLt

#print axioms matrix_issue_source_numerical
end HopperMatmulParam.Witness
