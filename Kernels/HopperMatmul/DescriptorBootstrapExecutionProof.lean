import Kernels.HopperMatmul.DescriptorBootstrapLoopProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def investigationOracle (thread : ThreadCoord (geometry params)) (answers : Witness.LoopAnswers) (tail : Oracle) : Oracle:=
  alternativeThreadOracle thread (Witness.loopOracle params (producerFlag params thread) answers tail 2 0)

def exitSteps (thread : ThreadCoord (geometry params)) : Nat:=if producerFlag params thread then 88 else 79

/-- This candidate has concrete finite step counts,not a chosen exit witness.
It is an instance of the unchanged original kernel. Consistency remains an
independent obligation; operational acceptance is not model acceptance. -/
noncomputable def execution (profile : MachineProfile) (initial : InitialMemory)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle) : ExecutionCandidate (kernel params profile initial):=
  ⟨fun thread=>investigationOracle thread (answers thread) (tail thread),exitSteps⟩

/-- Actual source snapshots for EVERY thread of this diagnostic candidate.
This retains the existing construction;it creates no new execution semantics,
Oracle or matching. The exact traces support whole-graph protocol inventory. -/
structure ThreadExecutionEvidence (profile : MachineProfile) (thread : ThreadCoord (geometry params))
    (O : Oracle) (steps : Nat) where
  entry : MachineState
  entryRun : runState params profile thread O (prefillSteps params thread+6)=entry
  entryPC : entry.pc=24
  entryRunning : entry.status=.running
  first : IterationSnapshot params profile thread O (prefillSteps params thread+6)
    0 params.slices (producerFlag params thread) entry
  second : IterationSnapshot params profile thread O (prefillSteps params thread+6+25)
    1 params.slices (producerFlag params thread) first.final
  firstSteps : first.steps=25
  secondSteps : second.steps=25
  firstPC : first.final.pc=24
  firstRunning : first.final.status=.running
  finalPC : second.final.pc=54
  finalRunning : second.final.status=.running
  values : Fin 4 → ℝ
  output : OutputSnapshot params thread (threadWord params thread) params.c values second.final
  completedRun : runState params profile thread O steps=output.final

theorem investigation_thread_evidence_exists
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (answers : Witness.LoopAnswers)
    (two : ∀ slice role element,(answers.payload slice role element).size=2) (tail : Oracle) :
    Nonempty (ThreadExecutionEvidence profile thread (investigationOracle thread answers tail) (exitSteps thread)):=by
  let suffix:=Witness.loopOracle params (producerFlag params thread) answers tail 2 0
  let O:=investigationOracle thread answers tail
  obtain ⟨entry,reached,pc,running,inputs,maps,threadIndex,base,accumulators,query,atQuery⟩:=
    alternative_loop_initialization_exists profile initial a b pre thread suffix
  obtain ⟨first,second,steps0,steps1,run0,run1,trace,finalPC,finalRunning,stable,finalQuery,finalAnswers,values⟩:=
    alternative_loop_50 profile initial a b pre thread O (producerFlag params thread) entry
      (prefillSteps params thread+6) answers two tail reached pc running inputs maps accumulators atQuery
  have finalThread : second.final.registers 5=some (.bits 32 (threadWord params thread)):=
    (stable 2).trans threadIndex
  have finalBase : second.final.registers 22=some (.bits 64 params.c):=(stable 5).trans base
  obtain ⟨output,exitedRun,exited,outputQuery⟩:=Witness.original_output_exists params profile initial a b pre
    thread O second.final (prefillSteps params thread+6+50) (answers.result 1)
    run1 finalPC finalRunning finalThread finalBase values
  have indexEq : prefillSteps params thread+6+50+14=exitSteps thread:=by
    cases producer : producerFlag params thread <;> simp [prefillSteps,exitSteps,producer]
  have finished : runState params profile thread O (exitSteps thread)=output.final:=by
    rw [←indexEq,exitedRun]
  have firstFrame:=loop_backedge_frame 0 params.slices first.refilled first.refillPC
  have firstPC : first.final.pc=24:=by
    change (loopBackedge 0 params.slices first.refilled).pc=24
    simpa only [show loopFlag 0 params.slices=true from by decide,↓reduceIte] using firstFrame.1
  have firstRunning : first.final.status=.running:=firstFrame.2.1.trans first.refillRunning
  exact ⟨⟨entry,reached,pc,running,first,second,steps0,steps1,firstPC,firstRunning,
    finalPC,finalRunning,answers.result 1,output,finished⟩⟩

theorem investigation_thread_exits
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (answers : Witness.LoopAnswers)
    (two : ∀ slice role element,(answers.payload slice role element).size=2) (tail : Oracle) :
    (runState params profile thread (investigationOracle thread answers tail) (exitSteps thread)).status=.exited:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread answers two tail
  rw [trace.completedRun]
  rfl

/-- Actual Complete/FaultFree only. Full CandidateConstraints and the
existence of a mixed-size race have NOT been established for this candidate. -/
theorem investigation_execution_complete
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle) :
    (execution profile initial answers tail).Complete ∧ (execution profile initial answers tail).FaultFree:=by
  have complete : (execution profile initial answers tail).Complete:=by
    intro thread
    exact investigation_thread_exits profile initial a b pre thread (answers thread) (two thread) (tail thread)
  exact ⟨complete,(execution profile initial answers tail).complete_faultFree complete⟩

def zeroAnswers : Witness.LoopAnswers:=
  ⟨fun _ _=>0,fun _ _=>0,fun _ _=>0,fun _ _ _=>⟨2,by decide,fun _=>.bits 0⟩⟩

noncomputable def exampleInitial : InitialMemory:=
  initialFor params (fun _ _=>1) (fun _ _=>1) (fun _=>.bits 0)

noncomputable def exampleExecution (profile : MachineProfile) : ExecutionCandidate (kernel params profile exampleInitial):=
  execution profile exampleInitial (fun _=>zeroAnswers) (fun _ _=>.scalar (.predicate false))

theorem example_pre : Pre params exampleInitial (fun _ _=>1) (fun _ _=>1):=
  original_pre_instance (fun _ _=>1) (fun _ _=>1) (fun _=>.bits 0)

theorem example_operationally_complete (profile : MachineProfile) :
    (exampleExecution profile).Complete ∧ (exampleExecution profile).FaultFree:=
  investigation_execution_complete profile exampleInitial (fun _ _=>1) (fun _ _=>1) example_pre
    (fun _=>zeroAnswers) (by intro thread slice role element;rfl) (fun _ _=>.scalar (.predicate false))

#print axioms investigation_thread_evidence_exists
#print axioms investigation_thread_exits
#print axioms investigation_execution_complete
#print axioms example_pre
#print axioms example_operationally_complete
end HopperMatmul.DescriptorBootstrap
