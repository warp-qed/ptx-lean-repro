import Kernels.AmpereTiledMatmul.WriteSpacesProof
import Kernels.AmpereTiledMatmul.GlobalWriteOutputProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shared_access_allocation_ge_four (p : Params) (thread : ThreadCoord (geometry p))
    (access : MemoryAccess SymbolicByte)
    (shared : access.footprint.space=.shared ((geometry p).threadId thread).cta)
    (physical : PhysicalByte) (value : SymbolicByte)
    (actual : access.atPhysical (memory p).layout physical value) : 4≤physical.allocation := by
  obtain ⟨address,hvalue,layout⟩:=actual
  have contains : access.footprint.contains address:=by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at hvalue
  have space:=contains.1.trans shared
  simp only [memory,space] at layout
  split at layout
  · cases layout
    change 4≤4+((geometry p).threadId thread).cta.block
    omega
  · cases layout

/-- Arbitrary graph write, not just a selected store witness: the completed
actual execution writes only C or shared storage, so it cannot overwrite A/B.
The graph's rf/co/sc arguments remain arbitrary here. -/
theorem consistent_graph_write_allocations (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (physical : PhysicalByte) (value : SymbolicByte)
    (written : (e.toGraph rf co sc).toByteGraph.writes id physical value) :
    physical.allocation=2 ∨ 4≤physical.allocation := by
  obtain ⟨w,constraints⟩:=consistent.witness
  obtain ⟨operation,memory,access,write,actual⟩:=written
  rcases graph_memory_cases p profile initial e rf co sc id operation memory with
    ⟨thread,event,member,_,eventMemory⟩ | ⟨site,_,rfl,_⟩
  · have spaces:=run_write_spaces p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) event operation access member eventMemory write
    rcases spaces with global | shared
    · exact Or.inl (consistent_complete_global_writes_only_C p profile initial a b pre e
        consistent complete w constraints thread event operation access physical value
        member eventMemory write global actual)
    · exact Or.inr (shared_access_allocation_ge_four p thread access shared physical value actual)
  · cases write

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (allocation offset id : Nat) (input : allocation=0 ∨ allocation=1) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation,offset⟩ value := by
  intro written
  have result:=consistent_graph_write_allocations p profile initial a b pre e consistent complete
    rf co sc id ⟨allocation,offset⟩ value written
  rcases input with rfl | rfl <;> rcases result with impossible | impossible <;> norm_num at impossible

/-- Untainted input reads follow from actual write exclusion, independently
of whether the global mixed-size-race guard can yet be proved. -/
theorem consistent_input_untainted (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (allocation offset id : Nat)
    (input : allocation=0 ∨ allocation=1) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨allocation,offset⟩ := by
  rintro (⟨write,value,actual,_,_⟩ | ⟨write,last,value,other,actual,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial a b pre e consistent complete rf co sc
      allocation offset write input value actual
  · exact consistent_input_unwritten p profile initial a b pre e consistent complete rf co sc
      allocation offset write input value actual

#print axioms shared_access_allocation_ge_four
#print axioms consistent_graph_write_allocations
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted
end AmpereTiledMatmul.Verification
