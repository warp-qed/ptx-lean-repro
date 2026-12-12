import Kernels.MoECombine.NativeGraphSourceFrameProof

namespace MoECombine.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The complete old footprint has exactly the same physical payload in
the enlarged table. Extra aliases do not change any byte of that access. -/
theorem buffer_physical (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (i : Fin (elements p)) (bytes : Fin 4 → SymbolicByte)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p buffer i bytes (buffer_no_wrap p initial first second pre buffer)).atPhysical
      larger.layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  obtain ⟨j,mapped,payload⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp physical
  have original:=buffer_byte_resolves p initial first second pre buffer i bytes j
  exact ⟨j,Option.some.inj (mapped.symm.trans (extension.layout _ _ original)),payload.symm⟩

/-- Every write in the complete enlarged graph is a real source output
store. All additional Observer records, including aliases, remain reads. -/
theorem complete_write_source (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p))
      (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
      (hi : row p thread*p.arena.h.toNat+col p thread<elements p) (left right : ℝ) (j : Fin 4),
      (e.toGraph rf co sc).event? id=some (outputEvent p thread
        (bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
          (realBytes .f32 (left+right)) (buffer_no_wrap p initial first second pre 2))) ∧
      byte=⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ ∧
      value=realBytes .f32 (left+right) j := by
  obtain ⟨thread,d,left,right,readA,readB,write,valid,answers,outcome,final,event,made,physical⟩:=
    complete_write_global_access p profile initial first second pre larger extension e complete rf co sc id byte value writing
  obtain ⟨hr,hc,hi,_,_,writeEq⟩:=valid_active_accesses p initial first second pre thread d valid left right readA readB write outcome
  rw [writeEq] at event physical
  obtain ⟨j,byteEq,payload⟩:=buffer_physical p initial first second pre larger extension 2
    ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right)) byte value physical
  exact ⟨thread,hr,hc,hi,left,right,j,event,byteEq,payload⟩

theorem complete_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=9 := by
  obtain ⟨thread,hr,hc,hi,left,right,j,event,byteEq,payload⟩:=
    complete_write_source p profile initial first second pre larger extension e complete rf co sc id byte value writing
  exact congrArg PhysicalByte.allocation byteEq

theorem complete_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (allocation offset id : Nat) (notOutput : allocation≠9) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation,offset⟩ value := by
  intro writing
  exact notOutput (complete_write_allocation p profile initial first second pre larger extension e complete rf co sc id _ value writing)

#print axioms buffer_physical
#print axioms complete_write_source
#print axioms complete_write_allocation
#print axioms complete_input_unwritten
end MoECombine.NativeFrame
