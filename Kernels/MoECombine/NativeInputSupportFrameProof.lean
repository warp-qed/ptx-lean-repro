import Kernels.MoECombine.NativeMemoryRegimeFrameProof

namespace MoECombine.NativeFrame
open PTX.Model

theorem extended_buffer_byte_resolves (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (i : Fin (elements p)) (bytes : Fin 4 → SymbolicByte) (j : Fin 4) :
    larger.layout ((bufferAccess p buffer i bytes (buffer_no_wrap p initial first second pre buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ :=
  extension.layout _ _ (buffer_byte_resolves p initial first second pre buffer i bytes j)

theorem extended_pre_buffer_layout (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (delta : Nat) (bound : delta<4*elements p) :
    larger.layout ⟨.global p.launch.device,BitVec.ofNat 64 ((bufferPointer p buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ :=
  extension.layout _ _ (pre_buffer_layout p initial first second pre buffer delta bound)

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (allocation offset id : Nat) (notOutput : allocation≠9) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation,offset⟩ value :=
  complete_input_unwritten p profile initial first second pre larger extension e complete rf co sc allocation offset id notOutput value

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (allocation offset id : Nat) (notOutput : allocation≠9) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨allocation,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_input_unwritten p profile initial first second pre larger extension e complete rf co sc allocation offset w notOutput v hw
  · exact complete_input_unwritten p profile initial first second pre larger extension e complete rf co sc allocation offset w notOutput v hw

#print axioms extended_buffer_byte_resolves
#print axioms extended_pre_buffer_layout
#print axioms consistent_input_untainted
end MoECombine.NativeFrame
