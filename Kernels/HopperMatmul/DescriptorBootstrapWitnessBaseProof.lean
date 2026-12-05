import Kernels.HopperMatmul.DescriptorBootstrapWitness
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem diagnosticWitness_rf_endpoints {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (mbarriers : MBarrierMatching) :
    ((diagnosticWitness e mbarriers).graph e).rfEndpoints:=by
  intro byte source read edge
  exact False.elim edge

theorem diagnosticWitness_co_endpoints {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (mbarriers : MBarrierMatching) :
    ((diagnosticWitness e mbarriers).graph e).coEndpoints:=by
  intro byte source target edge
  exact False.elim edge

/-- The original SCStructure comparison requirement is checked using source
absence of ordinary SC fences. Empty sc alone would not suffice. -/
theorem diagnosticWitness_sc_structure {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (complete : e.execution.Complete)
    (mbarriers : MBarrierMatching) : ((diagnosticWitness e mbarriers).graph e).SCStructure:=by
  refine ⟨?_,?_,?_⟩
  · intro id cycle
    cases cycle with
    | edge edge=>exact edge
    | tail before edge=>exact edge
  · intro first last edge
    exact False.elim edge
  · intro first last distinct firstSC lastSC strong
    exact False.elim (graph_no_sc_fence params _ _ e complete (diagnosticWitness e mbarriers) first firstSC)

theorem diagnosticWitness_actual_fault_free
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) : e.execution.FaultFree:=by
  rw [same]
  exact (investigation_execution_complete profile initial a b pre answers two tail).2

/-- The already proved memory-free implication is connected to this SAME
explicit witness. This remains conditional on its8protocolfields,which have
NOT all been constructed by the endpoint/SC proofs above. -/
theorem diagnosticWitness_memory_from_protocols
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (mbarriers : MBarrierMatching)
    (protocols : CausalityProtocolEvidence e (diagnosticWitness e mbarriers))
    (admitted : KernelAdmitted (kernel params profile initial)) :
    ((diagnosticWitness e mbarriers).graph e).toByteGraph.MemoryAxioms
      ((diagnosticWitness e mbarriers).graph e).po ((diagnosticWitness e mbarriers).cause e):=by
  exact investigation_memory_axioms_from_protocols profile initial a b pre answers two tail e same
    (diagnosticWitness e mbarriers) protocols admitted

#print axioms diagnosticWitness_rf_endpoints
#print axioms diagnosticWitness_co_endpoints
#print axioms diagnosticWitness_sc_structure
#print axioms diagnosticWitness_actual_fault_free
#print axioms diagnosticWitness_memory_from_protocols
end HopperMatmul.DescriptorBootstrap
