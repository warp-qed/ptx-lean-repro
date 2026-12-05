import Kernels.HopperMatmul.DescriptorBootstrapReadProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Actual first B input in the SAME complete investigation candidate.
This proves presence and footprint,not a race or a consistency witness. -/
theorem investigation_execution_read
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle) :
    ∃ (access : MemoryAccess SymbolicByte) (instruction : Nat),
      access.footprint.space=.shared ((geometry params).threadId (coord params 8)).cta ∧
      access.footprint.base=4098 ∧ access.footprint.size=2 ∧
      MachineState.wgmmaReadEvent ((geometry params).threadId (coord params 8)) instruction 8 access∈
        (execution profile initial answers tail).events:=by
  let thread:=coord params 8
  let suffix:=Witness.loopOracle params (producerFlag params thread) (answers thread) (tail thread) 2 0
  let O:=investigationOracle thread (answers thread) (tail thread)
  obtain ⟨entry,reached,pc,running,inputs,maps,threadIndex,base,accumulators,query,atQuery⟩:=
    alternative_loop_initialization_exists profile initial a b pre thread suffix
  obtain ⟨first,second,steps0,steps1,run0,run1,trace,finalPC,finalRunning,stable,finalQuery,finalAnswers,values⟩:=
    alternative_loop_50 profile initial a b pre thread O (producerFlag params thread) entry
      (prefillSteps params thread+6) (answers thread) (two thread) (tail thread)
      reached pc running inputs maps accumulators atQuery
  obtain ⟨access,space,baseRead,size,member⟩:=first_compute_B_read O entry first.computed
  refine ⟨access,(descriptorPrefix 0 first.computed.waited 5).instruction,space,baseRead,size,?_⟩
  apply (ExecutionCandidate.event_mem _ _).2
  refine ⟨thread,?_⟩
  change _ ∈ (runState params profile thread O (exitSteps thread)).events
  have sourceMember : MachineState.wgmmaReadEvent ((geometry params).threadId thread)
      (descriptorPrefix 0 first.computed.waited 5).instruction 8 access∈
      (runState params profile thread O (prefillSteps params thread+6+8+first.computed.polls+5+1)).events:=by
    rw [first.computeRun.issuedRun]
    exact member
  have producer : producerFlag params thread=false:=by decide
  have bound : prefillSteps params thread+6+8+first.computed.polls+5+1≤exitSteps thread:=by
    change first.computed.steps+refillTotalSteps 0 params.slices (producerFlag params thread)+3=25 at steps0
    change (8+first.computed.polls+5+1+3)+refillTotalSteps 0 params.slices (producerFlag params thread)+3=25 at steps0
    simp only [prefillSteps,exitSteps,producer,Bool.false_eq_true,↓reduceIte]
    omega
  exact MachineState.run_event_mem_of_le program (geometry params) thread profile (memory params) O
    source_admitted _ _ bound _ sourceMember
#print axioms investigation_execution_read
end HopperMatmul.DescriptorBootstrap
