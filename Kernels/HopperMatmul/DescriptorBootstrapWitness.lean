import Kernels.HopperMatmul.DescriptorBootstrapNoReverseCauseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model

/-- One graph for all subsequent witness fields. Empty relations are a
concrete existential choice,not a scheduler or a change to memory semantics.
Satisfaction of protocols is deliberately separate from these definitions. -/
noncomputable def diagnosticGraph {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) : ExecutionGraph SymbolicByte:=
  e.toGraph (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

/-- Initial,first-iteration and second-iteration CTA source invocations.
The actual generation laws still need proof;unused event IDs are harmless. -/
noncomputable def diagnosticCtaMatching (graph : ExecutionGraph SymbolicByte) : BarrierMatching:=
  ⟨fun id=>match graph.programPoint id with
    | none=>0
    | some point=>if point.instruction<19 then 0 else if point.instruction<50 then 1 else 2⟩

noncomputable def diagnosticWgmmaMatching (graph : ExecutionGraph SymbolicByte) : WgmmaMatching:=
  ⟨fun id=>match graph.programPoint id with
    | none=>0
    | some point=>if point.instruction<50 then 0 else 1⟩

/-- Control invocations have their OWN strictly increasing generations:
fence0,commit1,wait2,commit3,wait4. They are not collapsed to MMA generations. -/
noncomputable def diagnosticControlMatching (graph : ExecutionGraph SymbolicByte) : WgmmaControlMatching:=
  ⟨fun id=>match graph.wgmmaControl? id with
    | none=>0
    | some (point,record)=>match record.kind with
      | .fence=>0
      | .commit=>if point.instruction<50 then 1 else 3
      | .wait _=>if point.instruction<50 then 2 else 4⟩

/-- A SINGLE explicit relation/matching object. The mbarrier history is an
unresolved input and no constructor here asserts CausalityProtocolEvidence,
CandidateConstraints or Consistent. Unused collective matches still require
actual source-absence proofs before their protocols may be discharged. -/
noncomputable def diagnosticWitness {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (mbarriers : MBarrierMatching) : ConsistencyWitness:=
  { hardware:=.empty
    rf:=fun _ _ _=>False
    co:=fun _ _ _=>False
    sc:=fun _ _=>False
    barriers:=diagnosticCtaMatching (diagnosticGraph e)
    mbarriers:=mbarriers
    shuffles:=⟨fun _=>0⟩
    mma:=⟨fun _=>0⟩
    ldMatrix:=⟨fun _=>0⟩
    wgmma:=diagnosticWgmmaMatching (diagnosticGraph e)
    wgmmaControls:=diagnosticControlMatching (diagnosticGraph e) }

/-- Selecting control/protocol matchings does not select a different graph. -/
theorem diagnosticWitness_graph {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel params profile initial)) (mbarriers : MBarrierMatching) :
    (diagnosticWitness e mbarriers).graph e=diagnosticGraph e:=rfl

#print axioms diagnosticWitness_graph
end HopperMatmul.DescriptorBootstrap
