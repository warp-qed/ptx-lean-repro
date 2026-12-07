import Kernels.HopperMatmulParam.WitnessGroupCompletionOrderProof
import Kernels.HopperMatmulParam.SourceWgmmaLookupProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_wgmma_issue_phase_zero
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (n : WgmmaN)
    (record : WgmmaIssueRecord n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id = some (point,⟨n,record⟩)) :
    point.phase = 0 := by
  let e := matrixObserved p profile initial a b pre
  obtain ⟨thread,owner,member⟩ := graph_wgmma_point_in_source_thread p profile initial a b pre e w
    (matrix_observed_complete p profile initial a b pre) id point n record found
  exact (complete_source_wgmma_point_emitter p profile initial a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (matrix_observed_complete p profile initial a b pre thread)
    point member).2.2

/-- The actual explicit proxy-fence generator orders this issuing thread's
later WGMMA input reads. No issue-to-WGMMA-data edge is introduced. -/
theorem matrix_wgmma_proxy_fence_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph (matrixObserved p profile initial a b pre)).wgmmaProxyFenceOrder first last) :
    (matrixGraphClockKey p profile initial a b pre w first).Before
      (matrixGraphClockKey p profile initial a b pre w last) := by
  let e := matrixObserved p profile initial a b pre
  let g := w.graph e
  obtain ⟨operation,fenceEvent,fence,memory,access,readOf,fenceHere,fenceKind,mode,permits,
    before,memoryHere,selected,covers⟩ := edge
  obtain ⟨issue,readMemory,issued,effect,readHere,load,attributes⟩ := readOf
  obtain ⟨point,n,record,issuePoint,issueRecord,operationHere,issueHere,owner,clock,identity,completion⟩ := issued
  have operationEventHere := g.event_of_wgmma_issue operation point n record operationHere
  have operationPointHere := g.program_point_of_event operation _ point operationEventHere rfl
  obtain ⟨fencePoint,lastPoint,fencePointHere,lastPointHere,sameThread,order⟩ := before
  have lastEq := Option.some.inj (lastPointHere.symm.trans operationPointHere)
  rw [lastEq] at sameThread order
  have phase := matrix_wgmma_issue_phase_zero p profile initial a b pre w operation point n record operationHere
  have beforeClock : fencePoint.instruction < point.instruction := by
    rw [phase] at order
    rcases order with earlier | ⟨same,bad⟩ <;> omega
  obtain ⟨event,agent,slot,eventHere,eventOrigin⟩ :=
    matrix_async_effect_origin p profile initial a b pre w issue last issuePoint issueRecord issueHere effect
  rw [matrix_graph_clock_key_point p profile initial a b pre w first fencePoint fencePointHere,
    matrix_graph_clock_key_async p profile initial a b pre w last event issuePoint.thread issuePoint.instruction agent slot eventHere eventOrigin]
  change (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p fencePoint.thread)
      fencePoint.instruction fencePoint.phase false).Before
    (matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p issuePoint.thread)
      issuePoint.instruction 0 true)
  rw [←owner,←clock,sameThread]
  exact matrix_source_key_instruction_increase p profile initial a b pre
    (matrixOwnerCoord p point.thread) _ _ _ _ false true beforeClock

#print axioms matrix_wgmma_issue_phase_zero
#print axioms matrix_wgmma_proxy_fence_clock_key
end HopperMatmulParam.Witness
