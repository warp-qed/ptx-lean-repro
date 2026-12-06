import Kernels.HopperMatmul.DescriptorBootstrapWgmmaControlPointProof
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

/-- All128 actual aligned participants of ANY actual control invocation.
Only the original PC/kind/generation constraints are matched. -/
theorem investigation_wgmma_control_complete (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (record : WgmmaControlRecord) (found : (w.graph e).wgmmaControl? id=some (point,record)) :
    ∃ group,(w.graph e).validWgmmaControlGroup (diagnosticControlMatching (w.graph e)) id point record group ∧
      ∀ lane,(group.point lane).thread∈(geometry params).threads:=by
  classical
  obtain ⟨thread,site,pointEq,recordEq,generation⟩:=
    investigation_wgmma_control_data profile initial a b pre answers two tail e same w id point record found
  have each (lane : Fin 128):=investigation_wgmma_control_exists profile initial a b pre answers two tail e same
    w (coord params lane) site
  let ids (lane : Fin 128) : Nat:=Classical.choose (each lane)
  have data (lane : Fin 128) :
      (w.graph e).wgmmaControl? (ids lane)=some (diagnosticControlPoint (coord params lane) site,diagnosticControlRecord site) ∧
      (diagnosticControlMatching (w.graph e)).generation (ids lane)=site.val:=Classical.choose_spec (each lane)
  let group : WgmmaControlGroup:=⟨ids,fun lane=>diagnosticControlPoint (coord params lane) site,fun _=>diagnosticControlRecord site⟩
  refine ⟨group,?_,?_⟩
  · intro lane
    refine ⟨(data lane).1,?_,?_,(data lane).2.trans generation.symm,?_,?_⟩
    · change sameWarpgroup ((geometry params).threadId (coord params lane)) point.thread
      rw [pointEq]
      exact all_same_warpgroup params (coord params lane) thread
    · change wgmmaThreadLane ((geometry params).threadId (coord params lane))=lane
      rw [warpgroup_lane]
      rfl
    · change (diagnosticControlRecord site).pc=record.pc
      rw [recordEq]
    · change (diagnosticControlRecord site).kind=record.kind
      rw [recordEq]
  · intro lane
    exact (geometry params).threadId_mem (coord params lane)

/-- Complete ORIGINAL collective control protocol, without assuming or
asserting the guarded numerical result rule. -/
theorem investigation_wgmma_control_protocol (w : ConsistencyWitness) :
    (w.graph e).WgmmaControlProtocol (geometry params) (diagnosticControlMatching (w.graph e)):=by
  refine ⟨?_,?_,?_⟩
  · exact investigation_wgmma_control_complete profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_control_unique profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_control_order profile initial a b pre answers two tail e same w

theorem investigation_same_witness_wgmma_controls :
    ((diagnosticHistoryWitness e).graph e).WgmmaControlProtocol (geometry params) (diagnosticHistoryWitness e).wgmmaControls:=
  investigation_wgmma_control_protocol profile initial a b pre answers two tail e same (diagnosticHistoryWitness e)
end Actual

#print axioms investigation_wgmma_control_complete
#print axioms investigation_wgmma_control_protocol
#print axioms investigation_same_witness_wgmma_controls
end HopperMatmul.DescriptorBootstrap
