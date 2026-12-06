import Kernels.HopperMatmul.DescriptorBootstrapWgmmaLayoutProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Each chosen member is an ACTUAL graph operation with its actual record.
This is not a newly generated numerical or execution witness. -/
theorem investigation_wgmma_lane_member (w : ConsistencyWitness) (stage : Fin 2) (lane : Fin 128) :
    ∃ (id : Nat) (record : WgmmaIssueRecord 0),
      (w.graph e).wgmmaIssue? id=some (diagnosticWgmmaPoint (coord params lane) stage,⟨0,record⟩) ∧
      DiagnosticWgmmaLayout stage 0 record ∧
      (diagnosticWgmmaMatching (w.graph e)).generation id=stage.val:=by
  obtain ⟨id,n,record,found,generation⟩:=investigation_wgmma_point_exists profile initial a b pre answers two tail e same
    w (coord params lane) stage
  obtain ⟨thread,actualStage,pointEq,layout,actualGeneration⟩:=
    investigation_wgmma_layout_data profile initial a b pre answers two tail e same
      w id (diagnosticWgmmaPoint (coord params lane) stage) n record found
  have stages : actualStage=stage:=Fin.ext (actualGeneration.symm.trans generation)
  rw [stages] at layout
  have shape : n=0:=layout.1
  subst n
  exact ⟨id,record,found,layout,generation⟩

/-- Construct all128 ACTUAL collective participants for any actual issue.
Uniformity covers only the original protocol's PC/format/layout/flags;
input values and result values remain their actual arbitrary Oracle data. -/
theorem investigation_wgmma_group_complete (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    ∃ group,(w.graph e).validWgmmaGroup (diagnosticWgmmaMatching (w.graph e)) id point record group ∧
      ∀ lane,(group.point lane).thread∈(geometry params).threads:=by
  classical
  obtain ⟨thread,stage,pointEq,layout,generation⟩:=investigation_wgmma_layout_data profile initial a b pre answers two tail e same
    w id point n record found
  have shape : n=0:=layout.1
  subst n
  have each:=investigation_wgmma_lane_member profile initial a b pre answers two tail e same w stage
  let ids (lane : Fin 128) : Nat:=Classical.choose (each lane)
  let records (lane : Fin 128) : WgmmaIssueRecord 0:=Classical.choose (Classical.choose_spec (each lane))
  have data (lane : Fin 128) :
      (w.graph e).wgmmaIssue? (ids lane)=some (diagnosticWgmmaPoint (coord params lane) stage,⟨0,records lane⟩) ∧
      DiagnosticWgmmaLayout stage 0 (records lane) ∧
      (diagnosticWgmmaMatching (w.graph e)).generation (ids lane)=stage.val:=
    Classical.choose_spec (Classical.choose_spec (each lane))
  let group : WgmmaGroup 0:=⟨ids,fun lane=>diagnosticWgmmaPoint (coord params lane) stage,records⟩
  refine ⟨group,?_,?_⟩
  · intro lane
    have actualLayout:=(data lane).2.1
    refine ⟨(data lane).1,?_,?_,(data lane).2.2.trans generation.symm,
      actualLayout.2.1.trans layout.2.1.symm,
      actualLayout.2.2.1.trans layout.2.2.1.symm,?_,
      actualLayout.2.2.2.2.1.trans layout.2.2.2.2.1.symm,
      actualLayout.2.2.2.2.2.1.trans layout.2.2.2.2.2.1.symm,
      actualLayout.2.2.2.2.2.2.1.trans layout.2.2.2.2.2.2.1.symm,
      actualLayout.2.2.2.2.2.2.2.trans layout.2.2.2.2.2.2.2.symm⟩
    · change sameWarpgroup ((geometry params).threadId (coord params lane)) point.thread
      rw [pointEq]
      exact all_same_warpgroup params (coord params lane) thread
    · change wgmmaThreadLane ((geometry params).threadId (coord params lane))=lane
      rw [warpgroup_lane]
      rfl
    · change (records lane).aStorage.sameLayout record.aStorage
      rw [actualLayout.2.2.2.1,layout.2.2.2.1]
      exact ⟨rfl,rfl⟩
  · intro lane
    change (geometry params).threadId (coord params lane)∈(geometry params).threads
    exact (geometry params).threadId_mem (coord params lane)
end Actual

#print axioms investigation_wgmma_lane_member
#print axioms investigation_wgmma_group_complete
end HopperMatmul.DescriptorBootstrap
