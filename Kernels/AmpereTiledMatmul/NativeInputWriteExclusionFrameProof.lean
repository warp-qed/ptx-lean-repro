import Kernels.AmpereTiledMatmul.NativeNoMixedFrameProof
import Kernels.AmpereTiledMatmul.InputWriteExclusionProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Every real write in the full enlarged graph targets C or original
shared backing. Actual global views and physical aliases remain present;
the statement follows from the current source and old access coverage. -/
theorem graph_write_allocations (id : Nat) (physical : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes id physical value) :
    physical.allocation=2 ∨ 4≤physical.allocation := by
  obtain ⟨thread,event,operation,access,member,here,memory,write,allocated,oldPhysical⟩:=
    graph_write_from_original_access p profile initial a b pre larger extension e complete w constraints id physical value written
  have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    event operation access member memory write
  rcases spaces with global | shared
  · have found : (w.graph e).memory? id=some operation:=by
      simp only [ExecutionGraph.memory?,here,Option.bind_some]
      exact memory
    have newPhysical:=(extension.allocated_access_physical_iff access allocated physical value).mp oldPhysical
    exact Or.inl (graph_global_write_allocation_C p profile initial a b pre larger extension e complete w constraints
      id operation access physical value found write global newPhysical)
  · exact Or.inr (shared_access_allocation_ge_four p thread access shared physical value oldPhysical)

/-- Input A/B write exclusion is derived for every actual write endpoint.
It is not an extra launch Pre or a selected expected-value witness. -/
theorem input_unwritten (allocation offset id : Nat) (input : allocation=0 ∨ allocation=1) (value : SymbolicByte) :
    ¬(w.graph e).toByteGraph.writes id ⟨allocation,offset⟩ value := by
  intro written
  have result:=graph_write_allocations p profile initial a b pre larger extension e complete w constraints
    id ⟨allocation,offset⟩ value written
  rcases input with rfl | rfl <;> rcases result with impossible | impossible <;> norm_num at impossible

/-- The original taint definition cannot taint A/B when their actual write
endpoints are absent. This does not assume global race freedom. -/
theorem input_untainted (cause : PhysicalByte → Rel Nat) (allocation offset id : Nat)
    (input : allocation=0 ∨ allocation=1) :
    ¬(w.graph e).toByteGraph.tainted (w.graph e).po cause id ⟨allocation,offset⟩ := by
  rintro (⟨write,value,actual,_,_⟩ | ⟨write,last,value,other,actual,_,_,_⟩)
  · exact input_unwritten p profile initial a b pre larger extension e complete w constraints allocation offset write input value actual
  · exact input_unwritten p profile initial a b pre larger extension e complete w constraints allocation offset write input value actual

end
#print axioms graph_write_allocations
#print axioms input_unwritten
#print axioms input_untainted
end AmpereTiledMatmul.NativeFrame
