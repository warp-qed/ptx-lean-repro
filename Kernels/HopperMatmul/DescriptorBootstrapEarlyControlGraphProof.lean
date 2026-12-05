import Kernels.HopperMatmul.DescriptorBootstrapEarlyControlLoopProof
import Kernels.HopperMatmul.DescriptorBootstrapGraphWaitProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A proof-only cut in real instruction identity. Boundaries are classified
by their API role, not their list index. No model edge or scheduler is added. -/
def earlyEvent (event : Event SymbolicByte) : Prop:=
  match event.origin with
  | .program point=>point.instruction<19
  | .asynchronous _ instruction _ _=>instruction<19
  | .boundary _=>event.kind=.boundary .kernelStart
  | .observer ..=>False

def Early (graph : ExecutionGraph SymbolicByte) (id : Nat) : Prop:=
  ∃ event,graph.event? id=some event ∧ earlyEvent event

theorem investigation_early_program_no_blocked_control
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (kind : EventKind SymbolicByte)
    (found : (w.graph e).event? id=some ⟨.program point,kind⟩) (early : point.instruction<19) :
    forbiddenControlKind kind=false:=by
  let event : Event SymbolicByte:=⟨.program point,kind⟩
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,found⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  rw [same] at member
  change event∈(runState params profile thread (investigationOracle thread (answers thread) (tail thread))
    (exitSteps thread)).events at member
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread)
    (two thread) (tail thread)
  cases blocked : forbiddenControlKind kind with
  | false=>rfl
  | true=>
    have lower:=trace.early_control event member point kind rfl blocked
    omega

theorem investigation_group_wait_not_early
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (wait : AsyncWait)
    (found : (w.graph e).asyncWait? id=some (point,wait)) : ¬Early (w.graph e) id:=by
  have actual : (w.graph e).event? id=some ⟨.program point,.asyncWait wait⟩:=by
    unfold ExecutionGraph.asyncWait? at found
    cases eventHere : (w.graph e).event? id with
    | none=>simp [eventHere] at found
    | some event=>
      rcases event with ⟨origin,kind⟩
      cases origin <;> cases kind <;> simp_all
  rintro ⟨event,here,early⟩
  have equalEvent:=Option.some.inj (here.symm.trans actual)
  subst event
  have allowed:=investigation_early_program_no_blocked_control profile initial a b pre answers two tail e same w
    id point (.asyncWait wait) actual early
  cases allowed

theorem investigation_group_completion_not_into_early
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (first last : Nat) (early : Early (w.graph e) last) : ¬(w.graph e).groupCompletionOrder first last:=by
  rintro ⟨issue,point,wait,operation,required,effect,found,rest⟩
  exact investigation_group_wait_not_early profile initial a b pre answers two tail e same w last point wait found early

theorem investigation_mbarrier_phase_not_into_early
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (first last : Nat) (early : Early (w.graph e) last) : ¬(w.graph e).mbarrierPhaseSW w.mbarriers first last:=by
  rintro ⟨object,ai,wi,ar,wr,wait,state,ap,wp,before,hereA,hereB,release,acquire,operation,rest⟩
  obtain ⟨thread,stage,actual⟩:=investigation_graph_wait_source profile initial a b pre answers two tail e same w
    last wr wait hereB operation
  obtain ⟨event,here,early⟩:=early
  have equalEvent:=Option.some.inj (here.symm.trans actual)
  subst event
  change waitClock thread stage<19 at early
  unfold waitClock prefillSteps at early
  cases flag : producerFlag params thread <;> simp [flag] at early <;> omega

#print axioms investigation_early_program_no_blocked_control
#print axioms investigation_group_wait_not_early
#print axioms investigation_group_completion_not_into_early
#print axioms investigation_mbarrier_phase_not_into_early
end HopperMatmul.DescriptorBootstrap
