import Kernels.MoERouting.NativeAccessFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (d : ThreadData) (left right : ℝ)
      (read0 read1 write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      d.outcome=.active left right read0 read1 write ∧
      e.execution.finalState thread=d.final p thread ∧
      (e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (d.outputPtr+BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        (encodeInteger .w32 (routeWord left right)) 4=.ok write ∧
      write.atPhysical larger.layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial score0 score1 pre larger extension e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ |
      ⟨thread,d,hd,ha,hfinal,left,right,read0,read1,write,kind,kinds⟩ |
      ⟨site,hs,rfl,he⟩
  · cases hw
  · rcases kinds with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · cases hw
    · cases hw
    · have same : access=write := (Option.some.inj hw).symm
      subst access
      have valid:=hd.2.2.2.2
      rw [kind] at valid
      exact ⟨thread,d,left,right,read0,read1,write,hd,ha,kind,hfinal,he,valid.2.2.2,hphysical⟩
  · cases hw

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop) (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value:=by
  intro written
  obtain ⟨thread,inside,left,right,j,_,byteEq,_⟩:=complete_write_source p profile initial score0 score1 pre larger extension e complete rf co sc id ⟨3,offset⟩ value written
  have impossible:=congrArg PhysicalByte.allocation byteEq
  cases impossible

#print axioms complete_write_global_access
#print axioms complete_parameter_unwritten
end MoERouting.NativeFrame
