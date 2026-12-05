import Kernels.HopperMatmul.DescriptorBootstrapWitnessCtaProof
import Kernels.HopperMatmul.SourceIdentityOutputProof
import Common.PTX.SourceIdentityGraphRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Source-level original AsyncIdentityRules on any completed actual Hopper
execution. Ordinary Oracle answers and finite polling histories stay arbitrary. -/
theorem observed_async_identities (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).AsyncIdentityRules:=by
  apply observed_async_identity_rules e
  intro thread
  exact complete_thread_source_identity p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)

namespace DescriptorBootstrap
theorem diagnosticWitness_async_identities {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (complete : e.execution.Complete)
    (mbarriers : MBarrierMatching) : ((diagnosticWitness e mbarriers).graph e).AsyncIdentityRules:=
  observed_async_identities params profile initial e complete (diagnosticWitness e mbarriers)


section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem diagnosticWitness_full_arrivals (mbarriers : MBarrierMatching)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : ((diagnosticWitness e mbarriers).graph e).barrierArrival? id=some (point,use)) : use.count=none:=by
  obtain ⟨thread,generation,pointEq,useEq,generationEq⟩:=
    diagnostic_cta_arrival_data profile initial a b pre answers two tail e same mbarriers id point use found
  rw [useEq]

theorem diagnosticWitness_full_returns (mbarriers : MBarrierMatching)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : ((diagnosticWitness e mbarriers).graph e).barrierReturn? id=some (point,use)) : use.count=none:=by
  obtain ⟨thread,generation,pointEq,slot,phase,useEq,generationEq⟩:=
    diagnostic_cta_return_data profile initial a b pre answers two tail e same mbarriers id point use found
  rw [useEq]

/-- Four of the eight original causality protocol fields on ONE explicit
witness. The mbarrier/bulk/WGMMA fields and full Consistent remain unproved. -/
theorem diagnosticWitness_four_protocol_fields (mbarriers : MBarrierMatching) :
    ((diagnosticWitness e mbarriers).graph e).uniqueProgramPoints ∧
    ((diagnosticWitness e mbarriers).graph e).AsyncIdentityRules ∧
    ((diagnosticWitness e mbarriers).graph e).SCStructure ∧
    ((diagnosticWitness e mbarriers).graph e).FullCTABarrierRules
      (geometry params) (diagnosticWitness e mbarriers).barriers:=by
  have complete : e.execution.Complete:=by rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  exact ⟨diagnosticWitness_program_points e complete mbarriers,
    diagnosticWitness_async_identities e complete mbarriers,
    diagnosticWitness_sc_structure e complete mbarriers,
    diagnosticWitness_cta_rules profile initial a b pre answers two tail e same mbarriers⟩
end Actual
#print axioms diagnosticWitness_full_arrivals
#print axioms diagnosticWitness_full_returns
#print axioms diagnosticWitness_four_protocol_fields
#print axioms HopperMatmul.observed_async_identities
#print axioms diagnosticWitness_async_identities
end DescriptorBootstrap
end HopperMatmul
