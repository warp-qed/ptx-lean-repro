import Kernels.HopperMatmulParam.WitnessWgmmaInputBindingProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_wgmma_actual_input_bindings
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord multiplySpec.n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id =
      some (point,⟨multiplySpec.n,record⟩)) :
    MatrixWgmmaInputBindings (w.graph (matrixObserved p profile initial a b pre)) point record := by
  obtain ⟨thread,tile,idEq,pointEq⟩ := matrix_wgmma_actual_source p profile initial a b pre w
    id point multiplySpec.n record found
  have actual := matrix_wgmma_record_found p profile initial a b pre w thread tile
  rw [idEq,pointEq] at actual
  have records := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (Option.some.inj (actual.symm.trans found)))).2
  dsimp only at records
  have property := matrix_wgmma_record_input_bindings p profile initial a b pre w thread tile
  rw [pointEq,records] at property
  exact property

/-- Full common group participation/input protocol for the actual candidate,
with source-ordinal matching and original payload bindings. Control groups
and the guarded numerical rule are separate WgmmaProtocol obligations. -/
theorem matrix_wgmma_group_rules
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) :
    (w.graph (matrixObserved p profile initial a b pre)).WgmmaGroupRules (geometry p)
      (matrixWgmmaMatching p profile initial a b pre w) := by
  refine {
    form := ?_
    complete := matrix_wgmma_group_complete p profile initial a b pre w
    unique := matrix_wgmma_unique_generation p profile initial a b pre w
    generationOrder := matrix_wgmma_generation_order p profile initial a b pre w
    issued := ?_
    sharedA := ?_
    sharedB := ?_
  }
  · intro id point n record found
    obtain ⟨stage,ha,hb,hf,ht,hacc,hna,hnb⟩ :=
      graph_wgmma_operand_layout p profile initial a b pre (matrixObserved p profile initial a b pre) w
        (matrix_observed_complete p profile initial a b pre) id point n record found
    rw [hf]
    rfl
  · intro id point n record found
    have shape := (graph_wgmma_signature p profile initial a b pre (matrixObserved p profile initial a b pre)
      (matrix_observed_complete p profile initial a b pre) w id point n record found).1
    subst n
    obtain ⟨issue,here⟩ := (matrix_wgmma_actual_input_bindings p profile initial a b pre w id point record found).1
    exact ⟨issue,point,multiplySpec.n,record,⟨point.thread,point.instruction,1,0⟩,
      ⟨⟨point.thread,point.instruction,0⟩,.group .wgmma⟩,found,here,rfl,rfl,rfl,rfl⟩
  · intro id point n record descriptor transpose found storage element
    have shape := (graph_wgmma_signature p profile initial a b pre (matrixObserved p profile initial a b pre)
      (matrix_observed_complete p profile initial a b pre) w id point n record found).1
    subst n
    exact (matrix_wgmma_actual_input_bindings p profile initial a b pre w id point record found).2.1
      descriptor transpose storage element
  · intro id point n record found piece
    have shape := (graph_wgmma_signature p profile initial a b pre (matrixObserved p profile initial a b pre)
      (matrix_observed_complete p profile initial a b pre) w id point n record found).1
    subst n
    exact (matrix_wgmma_actual_input_bindings p profile initial a b pre w id point record found).2.2 piece

#print axioms matrix_wgmma_group_rules
end HopperMatmulParam.Witness
