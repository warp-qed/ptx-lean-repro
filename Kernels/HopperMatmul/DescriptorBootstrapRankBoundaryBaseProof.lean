import Kernels.HopperMatmul.DescriptorBootstrapRankProgramProof
import Common.PTX.RunClockBoundRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticNormalizedClock_le_offset (thread : ThreadId) (instruction : Nat) :
    diagnosticNormalizedClock thread instruction ≤ instruction+9:=by
  unfold diagnosticNormalizedClock
  split_ifs <;> omega

theorem diagnostic_boundary_start_score (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (event : Event SymbolicByte) (launch : LaunchId) (here : graph.event? id=some event)
    (origin : event.origin=.boundary launch) (kind : event.kind=.boundary .kernelStart) :
    diagnosticGraphScore graph id=(0,0,0):=by
  simp [diagnosticGraphScore,here,diagnosticEventScore,origin,kind]

theorem diagnostic_boundary_end_score (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (event : Event SymbolicByte) (launch : LaunchId) (here : graph.event? id=some event)
    (origin : event.origin=.boundary launch) (kind : event.kind=.boundary .kernelEnd) :
    diagnosticGraphScore graph id=(1000,0,0):=by
  simp [diagnosticGraphScore,here,diagnosticEventScore,origin,kind]

theorem diagnostic_observer_score (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (event : Event SymbolicByte) (launch : LaunchId) (address : ByteAddress)
    (here : graph.event? id=some event) (origin : event.origin=.observer launch address) :
    diagnosticGraphScore graph id=(1001,0,0):=by
  simp [diagnosticGraphScore,here,diagnosticEventScore,origin]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- The actual finite source trace bounds its source counters. This is not a
new global execution bound and imposes no restriction on admitted programs. -/
theorem investigation_program_clock_bound (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (found : (w.graph e).programPoint id=some point) :
    diagnosticNormalizedClock point.thread point.instruction < 1000:=by
  have complete : e.execution.Complete:=by
    rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  obtain ⟨event,here,origin⟩ : ∃ event,(w.graph e).event? id=some event ∧ event.origin=.program point:=by
    cases here : (w.graph e).event? id with
    | none=>simp [ExecutionGraph.programPoint,here] at found
    | some event=>
      refine ⟨event,rfl,?_⟩
      cases origin : event.origin <;>
        simp_all [ExecutionGraph.programPoint,Event.programPoint,EventOrigin.programPoint]
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed origin
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : point∈programPoints (e.execution.finalState thread).events:=
    List.mem_filterMap.mpr ⟨event,member,by simp [Event.programPoint,origin,EventOrigin.programPoint]⟩
  have property:=complete_thread_program_identity params profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  have before:=property.before point projected
  have bound:=MachineState.run_instruction_le_steps program (geometry params) thread profile (memory params)
    (e.execution.oracle thread) source_admitted (e.execution.steps thread)
  have stepsEq : e.execution.steps thread=exitSteps thread:=by rw [same];rfl
  have stepsBound : exitSteps thread ≤ 88:=by unfold exitSteps;split_ifs <;> omega
  have normalized:=diagnosticNormalizedClock_le_offset point.thread point.instruction
  change point.instruction < (runState params profile thread (e.execution.oracle thread) (e.execution.steps thread)).instruction at before
  change (runState params profile thread (e.execution.oracle thread) (e.execution.steps thread)).instruction ≤ e.execution.steps thread+1 at bound
  have finiteSteps : e.execution.steps thread ≤ 88:=stepsEq ▸ stepsBound
  omega
end Actual

#print axioms diagnosticNormalizedClock_le_offset
#print axioms diagnostic_boundary_start_score
#print axioms diagnostic_boundary_end_score
#print axioms diagnostic_observer_score
#print axioms investigation_program_clock_bound
end HopperMatmul.DescriptorBootstrap
