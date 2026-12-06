import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapGraphWaitProof
import Kernels.HopperMatmul.DescriptorBootstrapReverseIssueProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A real completion can occur only in the history of its actual physical
stage1 object. The existing history-entry rule supplies that binding. -/
theorem A1CompletionEvidence.history_object {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (copy : A1CompletionEvidence e w) (rules : (w.graph e).MBarrierProtocol w.mbarriers)
    (object : PhysicalByte) (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index copy.complete) : object=stageObject 1:=by
  obtain ⟨record,here,layout,valid⟩:=rules.entries object index copy.complete position
  have actual : (w.graph e).mbarrier? copy.complete=some
      ⟨objectAddress params (coord params 0) 1,.release,.cluster,.update (.completeTx 2240) none⟩:=by
    simp only [ExecutionGraph.mbarrier?,copy.completeHere]
  have recordEq:=Option.some.inj (here.symm.trans actual)
  rw [recordEq] at layout
  have physical : (w.graph e).layout (objectAddress params (coord params 0) 1)=some (stageObject 1):=
    barrier_object_layout params (coord params 0) 1
  exact Option.some.inj (layout.symm.trans physical)

/-- Every acquiring completion of this OWNED A1 data effect must use an
actual second-round(stage1) source wait. No early,stage0,failed or unrelated
completion can substitute. This does not assert a wait-to-WGMMA base path. -/
theorem A1CompletionEvidence.acquiring_wait_source
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (copy : A1CompletionEvidence e w) (constraints : CausalityOrderingEvidence e w)
    (effect waitId : Nat) (owned : (w.graph e).asyncEffectOf copy.issue effect)
    (acquiring : (w.graph e).bulkAcquiringCompletion w.mbarriers effect waitId) :
    ∃ thread : ThreadCoord (geometry params),
      (w.graph e).event? waitId=some (successfulAcquireEvent params thread 1 (prefillSteps params thread+40)):=by
  obtain ⟨issue,outerRecord,otherEffect,hasMemory,observed,scope,outerHere,acquire⟩:=acquiring
  have issueEq:=(w.graph e).async_effect_has_unique_issue constraints.asyncIdentities copy.issue issue effect owned otherEffect
  subst issue
  obtain ⟨complete,object,ci,wi,control,waitRecord,wait,state,completion,cp,wp,before,
    controlHere,waitHere,operation,success,active,epoch,primary⟩:=observed
  have completeEq:=copy.unique constraints.bulkCompletion complete completion
  subst complete
  have objectEq:=copy.history_object constraints.mbarriers object ci cp
  obtain ⟨thread,stage,source⟩:=investigation_graph_wait_source profile initial a b pre answers two tail e same w
    waitId waitRecord wait waitHere operation
  have sourceRecord : (w.graph e).mbarrier? waitId=some
      (successfulAcquireRecord params thread (BitVec.ofNat 32 stage.val)):=by
    simp only [ExecutionGraph.mbarrier?,source,successfulAcquireEvent]
  obtain ⟨entry,entryHere,layout,valid⟩:=constraints.mbarriers.entries object wi waitId wp
  have entryEq:=Option.some.inj (entryHere.symm.trans sourceRecord)
  rw [entryEq] at layout
  have stageIndexEq : stageIndex (BitVec.ofNat 32 stage.val)=stage:=by fin_cases stage <;> rfl
  have sourceLayout : (w.graph e).layout
      (successfulAcquireRecord params thread (BitVec.ofNat 32 stage.val)).address=some (stageObject stage):=by
    change (memory params).layout (objectAddress params thread (stageIndex (BitVec.ofNat 32 stage.val)))=_
    rw [stageIndexEq]
    exact barrier_object_layout params thread stage
  have sameStage : stage=1:=stage_object_injective (Option.some.inj (sourceLayout.symm.trans layout) |>.trans objectEq)
  subst stage
  refine ⟨thread,?_⟩
  have clock : waitClock thread 1=prefillSteps params thread+40:=by simp [waitClock,Nat.add_assoc]
  have one : BitVec.ofNat 32 ((1:Fin 2).val)=(1:BitVec 32):=by decide
  simpa only [clock,one] using source

#print axioms A1CompletionEvidence.history_object
#print axioms A1CompletionEvidence.acquiring_wait_source
end HopperMatmul.DescriptorBootstrap
