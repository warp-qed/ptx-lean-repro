import Kernels.AmpereTiledMatmul.NativeSharedWriteRaceExclusionFrameProof
import Kernels.AmpereTiledMatmul.NativeGlobalWriteShapeFrameProof
import Kernels.AmpereTiledMatmul.SharedUntaintedProof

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

/-- Any real writer of original shared backing has a real own-CTA shared
facet. Global aliases are not forbidden; source writes still target C. -/
theorem graph_write_at_shared_allocation (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (sharedAllocation : 4≤byte.allocation) (written : (w.graph e).toByteGraph.writes id byte value) :
    ∃ (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) (cta : CTAId),
      (w.graph e).memory? id=some operation ∧ operation.write=some access ∧ access.footprint.space=.shared cta := by
  obtain ⟨thread,event,operation,access,member,here,memory,write,allocated,oldPhysical⟩:=
    graph_write_from_original_access p profile initial a b pre larger extension e complete w constraints id byte value written
  have found : (w.graph e).memory? id=some operation:=by
    simp only [ExecutionGraph.memory?,here,Option.bind_some]
    exact memory
  have spaces:=run_write_spaces p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    event operation access member memory write
  rcases spaces with global | shared
  · have physical:=(extension.allocated_access_physical_iff access allocated byte value).mp oldPhysical
    have output:=graph_global_write_allocation_C p profile initial a b pre larger extension e complete w constraints
      id operation access byte value found write global physical
    omega
  · exact ⟨operation,access,((geometry p).threadId thread).cta,found,write,shared⟩

/-- The actual read facet supplies original coverage before shared
allocation identity is used. Arbitrary newly allocated shared views are
not silently assumed to have the original physical backing. -/
theorem actual_shared_byte_untainted (read : Nat) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (cta : CTAId)
    (found : (w.graph e).memory? read=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared cta) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical larger.layout byte value) :
    ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
  have oldPhysical:=selected_shared_original_physical p profile initial a b pre larger extension e complete w constraints
    read operation access cta found (Or.inl reading) shared byte value physical
  have allocation:=shared_physical_allocation_ge_four p access cta shared byte value oldPhysical
  rintro (⟨write,v,written,race,_⟩ | ⟨write,other,v,u,written,_,race,_⟩)
  · obtain ⟨writeOperation,writeAccess,writeCTA,actual,selected,space⟩:=
      graph_write_at_shared_allocation p profile initial a b pre larger extension e complete w constraints write byte v allocation written
    exact graph_shared_write_no_race p profile initial a b pre larger extension e complete w constraints
      write read writeOperation writeAccess writeCTA actual selected space
      (data_race_reversed (w.graph e) (w.cause e) read write race)
  · obtain ⟨writeOperation,writeAccess,writeCTA,actual,selected,space⟩:=
      graph_write_at_shared_allocation p profile initial a b pre larger extension e complete w constraints write byte v allocation written
    exact graph_shared_write_no_race p profile initial a b pre larger extension e complete w constraints
      write other writeOperation writeAccess writeCTA actual selected space race

end
#print axioms graph_write_at_shared_allocation
#print axioms actual_shared_byte_untainted
end AmpereTiledMatmul.NativeFrame
