import Kernels.HopperMatmul.DescriptorBootstrapWriteBaseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Retain the actual two consumer computations and their source runs.
These snapshots supply the later real waits; no protocol matching is chosen. -/
structure ReadLoopEvidence {profile : MachineProfile} {initial : InitialMemory}
    (candidate : ExecutionCandidate (kernel params profile initial)) where
  entry : MachineState
  first : IterationSnapshot params profile (coord params 8) (candidate.oracle (coord params 8))
    15 0 params.slices false entry
  second : IterationSnapshot params profile (coord params 8) (candidate.oracle (coord params 8))
    40 1 params.slices false first.final
  entryPC : entry.pc=24
  entryRunning : entry.status=.running
  firstSteps : first.steps=25
  secondSteps : second.steps=25
  firstPC : first.final.pc=24
  firstRunning : first.final.status=.running
  complete : candidate.Complete

theorem investigation_read_loop_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle) :
    Nonempty (ReadLoopEvidence (execution profile initial answers tail)):=by
  let thread:=coord params 8
  let suffix:=Witness.loopOracle params (producerFlag params thread) (answers thread) (tail thread) 2 0
  let O:=investigationOracle thread (answers thread) (tail thread)
  obtain ⟨entry,reached,pc,running,inputs,maps,threadIndex,base,accumulators,query,atQuery⟩:=
    alternative_loop_initialization_exists profile initial a b pre thread suffix
  obtain ⟨first,second,steps0,steps1,run0,run1,trace,finalPC,finalRunning,stable,finalQuery,finalAnswers,values⟩:=
    alternative_loop_50 profile initial a b pre thread O (producerFlag params thread) entry
      (prefillSteps params thread+6) (answers thread) (two thread) (tail thread)
      reached pc running inputs maps accumulators atQuery
  have control:=loop_backedge_frame 0 params.slices first.refilled first.refillPC
  have firstPC : first.final.pc=24:=by
    change (loopBackedge 0 params.slices first.refilled).pc=24
    simpa only [show loopFlag 0 params.slices=true from by decide,↓reduceIte] using control.1
  have firstRunning : first.final.status=.running:=control.2.1.trans first.refillRunning
  have complete:=(investigation_execution_complete profile initial a b pre answers two tail).1
  exact ⟨⟨entry,first,second,pc,running,steps0,steps1,firstPC,firstRunning,complete⟩⟩

theorem observed_read_loop_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) :
    Nonempty (ReadLoopEvidence e.execution):=by
  rw [same]
  exact investigation_read_loop_exists profile initial a b pre answers two tail

#print axioms investigation_read_loop_exists
#print axioms observed_read_loop_exists
end HopperMatmul.DescriptorBootstrap
