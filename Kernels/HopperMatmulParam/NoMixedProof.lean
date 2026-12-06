import Kernels.HopperMatmulParam.MemoryRaceEndpointProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- The unchanged numerical Pre and actual complete source imply the global
mixed-size guard on the SAME candidate/witness. No race-freedom assumption,
SC schedule, Oracle restriction or result premise is added. -/
theorem complete_pre_no_mixed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) :
    (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e):=by
  intro first second race
  have raceCopy:=race
  obtain ⟨byte,conflict,noForward,noBackward,noStrong⟩:=raceCopy
  have allocation : byte.allocation=2 ∨ byte.allocation=6:=by
    rcases conflict.2.2 with ⟨⟨value,written⟩,_⟩ | ⟨_,⟨value,written⟩⟩
    · exact graph_write_allocation_of_original_pre p profile initial a b pre e
        (kernel_admitted p profile initial) complete w first byte value written
    · exact graph_write_allocation_of_original_pre p profile initial a b pre e
        (kernel_admitted p profile initial) complete w second byte value written
  obtain ⟨⟨firstOperation,firstAccess,firstValue,firstHere,firstSelected,firstPhysical⟩,
    ⟨secondOperation,secondAccess,secondValue,secondHere,secondSelected,secondPhysical⟩⟩:=
      (w.graph e).toByteGraph.conflictAt_access_endpoints byte first second conflict
  obtain ⟨firstWell,firstShapes⟩:=racing_endpoint_shape p profile initial a b pre e complete w
    first second firstOperation firstAccess firstValue byte allocation firstHere firstSelected firstPhysical (Or.inl race)
  obtain ⟨secondWell,secondShapes⟩:=racing_endpoint_shape p profile initial a b pre e complete w
    second first secondOperation secondAccess secondValue byte allocation secondHere secondSelected secondPhysical (Or.inr race)
  exact ByteGraph.uniformSize_of_aligned_overlap (w.graph e).toByteGraph first second
    firstOperation secondOperation (if byte.allocation=6 then 2 else 4)
    firstHere secondHere firstWell secondWell firstShapes secondShapes conflict.2.1

/-- The original guarded memory laws now apply, derived from actual source
accesses and API ordering on the same candidate. This does not by itself
prove shared-input untaintedness, matrix Post or joint non-vacuity. -/
theorem candidate_memory_laws_of_pre (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e):=
  constraints.enabled_memory_laws (complete_pre_no_mixed p profile initial a b pre e complete w)

#print axioms complete_pre_no_mixed
#print axioms candidate_memory_laws_of_pre
end HopperMatmulParam
