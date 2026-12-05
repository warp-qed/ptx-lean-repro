import Kernels.HopperMatmul.DescriptorBootstrapThreadWaitProof
import Kernels.HopperMatmul.AllBarrierGraphProof
import Common.PTX.WgmmaObservedEventRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def waitClock (thread : ThreadCoord (geometry params)) (stage : Fin 2) : Nat:=
  prefillSteps params thread+15+25*stage.val

/-- Exhaustive coverage,not just existence of selected waits: EVERY actual
mbarrier wait in this observed candidate is one of the two real successful
source polls of its emitting thread. Initial and asynchronous completion
records are preserved and classified separately by the existing provenance. -/
theorem investigation_graph_wait_source
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (id : Nat) (record : MBarrierRecord) (wait : MBarrierWaitRecord)
    (found : (w.graph e).mbarrier? id=some record) (operation : record.operation=.wait wait) :
    ∃ (thread : ThreadCoord (geometry params)) (stage : Fin 2),
      (w.graph e).event? id=some (successfulAcquireEvent params thread (BitVec.ofNat 32 stage.val) (waitClock thread stage)):=by
  have complete : e.execution.Complete:=by
    rw [same]
    exact (investigation_execution_complete profile initial a b pre answers two tail).1
  rcases graph_mbarrier_record_shape params profile initial e w complete id record found with
    ⟨emitter,point,here,shape⟩ | completion
  · let event : Event SymbolicByte:=⟨.program point,.mbarrier record⟩
    change (w.graph e).event? id=some event at here
    have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
    have raw:=observed_program_event_in_execution e event point observed rfl
    obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
    rw [same] at member
    change event∈(runState params profile thread (investigationOracle thread (answers thread) (tail thread))
      (exitSteps thread)).events at member
    obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread)
      (two thread) (tail thread)
    have allowed:=trace.program_wait_list event member point record rfl wait operation
    rw [trace.wait_events_clocks] at allowed
    rcases List.mem_cons.mp allowed with first | last
    · refine ⟨thread,0,?_⟩
      change (w.graph e).event? id=some (successfulAcquireEvent params thread 0 (prefillSteps params thread+15))
      change event=successfulAcquireEvent params thread 0 (prefillSteps params thread+15) at first
      rw [first] at here
      exact here
    · have second:=List.mem_singleton.mp last
      refine ⟨thread,1,?_⟩
      have clock : waitClock thread 1=prefillSteps params thread+40:=by simp [waitClock,Nat.add_assoc]
      rw [clock]
      change (w.graph e).event? id=some (successfulAcquireEvent params thread 1 (prefillSteps params thread+40))
      change event=successfulAcquireEvent params thread 1 (prefillSteps params thread+40) at second
      rw [second] at here
      exact here
  · obtain ⟨bytes,update,semantics,scope⟩:=completion
    rw [operation] at update
    cases update

/-- In particular,no early initialization/prefill event can act as a
successful acquiring wait for an incoming-copy completion. -/
theorem investigation_graph_wait_after_ready
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (id : Nat) (record : MBarrierRecord) (wait : MBarrierWaitRecord)
    (found : (w.graph e).mbarrier? id=some record) (operation : record.operation=.wait wait) :
    ∃ (thread : ThreadCoord (geometry params)) (point : ProgramPoint),
      (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩ ∧
      point.thread=(geometry params).threadId thread ∧ prefillSteps params thread+7≤point.instruction:=by
  obtain ⟨thread,stage,here⟩:=investigation_graph_wait_source profile initial a b pre answers two tail e same w id record wait found operation
  have actual : (w.graph e).mbarrier? id=some (successfulAcquireRecord params thread (BitVec.ofNat 32 stage.val)):=by
    simp only [ExecutionGraph.mbarrier?,here,successfulAcquireEvent]
  have recordEq : record=successfulAcquireRecord params thread (BitVec.ofNat 32 stage.val):=
    Option.some.inj (found.symm.trans actual)
  refine ⟨thread,⟨(geometry params).threadId thread,waitClock thread stage,0,0⟩,?_,rfl,?_⟩
  · simpa only [recordEq,successfulAcquireEvent] using here
  · simp only [waitClock]
    omega

#print axioms investigation_graph_wait_source
#print axioms investigation_graph_wait_after_ready
end HopperMatmul.DescriptorBootstrap
