import Kernels.HopperMatmulParam.WitnessProxyPreservedClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
  (w : ConsistencyWitness)
local notation "g" => w.graph (matrixObserved p profile initial a b pre)
local notation "matching" => matrixMBarrierMatching p profile initial a b pre
local notation "key" => matrixGraphClockKey p profile initial a b pre w

/-- Equal proof keys for two actual effects of one issue do not add any
data-to-complete edge to base causality. -/
theorem matrix_same_issue_effect_key (issue first last : Nat)
    (firstEffect : (g).asyncEffectOf issue first)
    (lastEffect : (g).asyncEffectOf issue last) :
    key first = key last := by
  obtain ⟨point,record,event,found,here,identity⟩ := firstEffect
  have firstOrigin := matrix_async_effect_origin p profile initial a b pre w issue first point record found
    ⟨point,record,event,found,here,identity⟩
  obtain ⟨firstEvent,firstAgent,firstSlot,firstHere,firstOwner⟩ := firstOrigin
  obtain ⟨lastEvent,lastAgent,lastSlot,lastHere,lastOwner⟩ :=
    matrix_async_effect_origin p profile initial a b pre w issue last point record found lastEffect
  rw [matrix_graph_clock_key_async p profile initial a b pre w first firstEvent point.thread point.instruction firstAgent firstSlot firstHere firstOwner,
    matrix_graph_clock_key_async p profile initial a b pre w last lastEvent point.thread point.instruction lastAgent lastSlot lastHere lastOwner]

/-- Actual observed complete-tx and its acquiring wait instantiate the
existing mbarrierPhaseSW, including scope and lifetime conditions. -/
theorem matrix_observed_bulk_completion_key (issue waitId : Nat)
    (observed : (g).observesBulkCompletion matching issue waitId)
    (scope : (g).bulkReleaseCompletionInScope issue waitId)
    (record : MBarrierRecord) (recordHere : (g).mbarrier? waitId = some record)
    (acquire : record.hasAcquire = true) :
    ∃ complete,(g).bulkCompleteTxOf issue complete ∧ (key complete).Before (key waitId) := by
  obtain ⟨complete,object,ci,wi,control,waitRecord,wait,state,own,firstPosition,lastPosition,
    before,controlHere,waitHere,operation,success,active,epoch,observes⟩ := observed
  obtain ⟨scopedComplete,scopedOwn,strong⟩ := scope
  have same := (matrix_bulk_completion_protocol p profile initial a b pre w).unique issue complete scopedComplete own scopedOwn
  subst scopedComplete
  have records := Option.some.inj (recordHere.symm.trans waitHere)
  subst record
  obtain ⟨point,issueRecord,address,bytes,actualControl,issueHere,completion,effect,actualHere,
    actualAddress,actualOperation,semantics,actualScope⟩ := own
  have controls := Option.some.inj (actualHere.symm.trans controlHere)
  subst actualControl
  have release : control.hasRelease = true := by
    simp [MBarrierRecord.hasRelease,actualOperation,semantics]
  refine ⟨complete,⟨point,issueRecord,address,bytes,control,issueHere,completion,effect,
    actualHere,actualAddress,actualOperation,semantics,actualScope⟩,?_⟩
  exact matrix_mbarrier_phase_sw_clock_key p profile initial a b pre w complete waitId
    ⟨object,ci,wi,control,waitRecord,wait,state,firstPosition,lastPosition,before,
      controlHere,waitHere,release,acquire,operation,active,epoch,observes,strong⟩

theorem matrix_bulk_acquiring_clock_key (effect waitId : Nat)
    (acquiring : (g).bulkAcquiringCompletion matching effect waitId) :
    (key effect).Before (key waitId) := by
  obtain ⟨issue,record,effectOf,memory,observed,scope,recordHere,acquire⟩ := acquiring
  obtain ⟨complete,owned,before⟩ := matrix_observed_bulk_completion_key p profile initial a b pre w
    issue waitId observed scope record recordHere acquire
  obtain ⟨point,issueRecord,address,bytes,control,found,completion,completeEffect,rest⟩ := owned
  rw [matrix_same_issue_effect_key p profile initial a b pre w issue effect complete effectOf completeEffect]
  exact before

theorem matrix_async_wait_family (id : Nat) (point : ProgramPoint) (record : AsyncWait)
    (found : (g).asyncWait? id = some (point,record)) : record.family = .wgmma := by
  have here := matrix_async_wait_event p profile initial a b pre w id point record found
  obtain ⟨actual,origin,slot,phase,family,pending,full⟩ :=
    graph_source_event_form p profile initial a b pre (matrixObserved p profile initial a b pre)
      (matrix_observed_complete p profile initial a b pre) w id _ here
  exact family

theorem matrix_no_copy_acquiring_completion (effect waitId : Nat) :
    ¬ (g).copyMBarrierAcquiringCompletion matching effect waitId := by
  rintro ⟨copyIssue,arrivalIssue,arrival,record,effectOf,memory,tracks,rest⟩
  obtain ⟨copyPoint,copyRecord,copyFound,copyCompletion,before,
    point,issueRecord,address,increment,control,found,completion,other⟩ := tracks
  exact graph_source_no_copy_mbarrier_issue p profile initial a b pre (matrixObserved p profile initial a b pre)
    (matrix_observed_complete p profile initial a b pre) w arrivalIssue point issueRecord found address increment completion
end
#print axioms matrix_same_issue_effect_key
#print axioms matrix_observed_bulk_completion_key
#print axioms matrix_bulk_acquiring_clock_key
#print axioms matrix_no_copy_acquiring_completion
end HopperMatmulParam.Witness
