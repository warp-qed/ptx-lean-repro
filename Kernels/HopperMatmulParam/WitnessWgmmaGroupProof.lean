import Kernels.HopperMatmulParam.WitnessWgmmaRecordProof
import Kernels.HopperMatmulParam.WgmmaGraphSignatureProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_wgmma_records_compatible
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (first last : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    let left := matrixWgmmaRecord p profile initial a b pre w first tile
    let right := matrixWgmmaRecord p profile initial a b pre w last tile
    left.pc = right.pc ∧ left.format = right.format ∧ left.aStorage.sameLayout right.aStorage ∧
      left.bDescriptor = right.bDescriptor ∧ left.transposeB = right.transposeB ∧
      left.negateA = right.negateA ∧ left.negateB = right.negateB := by
  obtain ⟨lc,li,la,lb,lf,lt,lp,lnA,lnB,lacc⟩ :=
    matrix_wgmma_record_facts p profile initial a b pre w first tile
  obtain ⟨rc,ri,ra,rb,rf,rt,rp,rnA,rnB,racc⟩ :=
    matrix_wgmma_record_facts p profile initial a b pre w last tile
  have counters : lc = rc := BitVec.eq_of_toNat_eq (li.trans ri.symm)
  subst rc
  refine ⟨lp.trans rp.symm,lf.trans rf.symm,?_,lb.trans rb.symm,
    lt.trans rt.symm,lnA.trans rnA.symm,lnB.trans rnB.symm⟩
  rw [la,ra]
  simp [WgmmaAStorage.sameLayout]

noncomputable def matrixWgmmaGroup
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (tile : Fin p.slices.toNat) : WgmmaGroup multiplySpec.n where
  id lane := (matrixWgmmaSequence p profile initial a b pre w (coord p lane)).id tile
  point lane := (matrixWgmmaSequence p profile initial a b pre w (coord p lane)).point tile
  record lane := matrixWgmmaRecord p profile initial a b pre w (coord p lane) tile

theorem matrix_wgmma_group_valid
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (w.graph (matrixObserved p profile initial a b pre)).validWgmmaGroup
      (matrixWgmmaMatching p profile initial a b pre w)
      ((matrixWgmmaSequence p profile initial a b pre w thread).id tile)
      ((matrixWgmmaSequence p profile initial a b pre w thread).point tile)
      (matrixWgmmaRecord p profile initial a b pre w thread tile)
      (matrixWgmmaGroup p profile initial a b pre w tile) := by
  intro lane
  have leftOwner := (matrixWgmmaSequence p profile initial a b pre w (coord p lane)).owner tile
  have rightOwner := (matrixWgmmaSequence p profile initial a b pre w thread).owner tile
  have compatible := matrix_wgmma_records_compatible p profile initial a b pre w (coord p lane) thread tile
  refine ⟨matrix_wgmma_record_found p profile initial a b pre w (coord p lane) tile,
    ?_,?_,?_,compatible⟩
  · change sameWarpgroup
      ((matrixWgmmaSequence p profile initial a b pre w (coord p lane)).point tile).thread
      ((matrixWgmmaSequence p profile initial a b pre w thread).point tile).thread
    rw [leftOwner,rightOwner]
    exact all_same_warpgroup p _ _
  · change wgmmaThreadLane
      ((matrixWgmmaSequence p profile initial a b pre w (coord p lane)).point tile).thread = lane
    rw [leftOwner]
    exact coord_lane p lane
  · change (matrixWgmmaMatching p profile initial a b pre w).generation
        ((matrixWgmmaSequence p profile initial a b pre w (coord p lane)).id tile) =
      (matrixWgmmaMatching p profile initial a b pre w).generation
        ((matrixWgmmaSequence p profile initial a b pre w thread).id tile)
    rw [matrix_wgmma_generation_at,matrix_wgmma_generation_at]

theorem matrix_wgmma_group_complete
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id = some (point,⟨n,record⟩)) :
    ∃ group, (w.graph (matrixObserved p profile initial a b pre)).validWgmmaGroup
      (matrixWgmmaMatching p profile initial a b pre w) id point record group ∧
      ∀ lane, (group.point lane).thread ∈ (geometry p).threads := by
  have shape := (graph_wgmma_signature p profile initial a b pre (matrixObserved p profile initial a b pre)
    (matrix_observed_complete p profile initial a b pre) w id point n record found).1
  subst n
  obtain ⟨thread,tile,idEq,pointEq⟩ := matrix_wgmma_actual_source p profile initial a b pre w id point 0 record found
  have actual := matrix_wgmma_record_found p profile initial a b pre w thread tile
  rw [idEq,pointEq] at actual
  have sigmaEq := congrArg Prod.snd (Option.some.inj (actual.symm.trans found))
  have records := eq_of_heq (Sigma.mk.inj sigmaEq).2
  refine ⟨matrixWgmmaGroup p profile initial a b pre w tile,?_,?_⟩
  · have valid := matrix_wgmma_group_valid p profile initial a b pre w thread tile
    rw [idEq,pointEq,records] at valid
    exact valid
  · intro lane
    change ((matrixWgmmaSequence p profile initial a b pre w (coord p lane)).point tile).thread ∈ _
    rw [(matrixWgmmaSequence p profile initial a b pre w (coord p lane)).owner tile]
    exact (geometry p).threadId_mem (coord p lane)

#print axioms matrix_wgmma_group_complete
end HopperMatmulParam.Witness
