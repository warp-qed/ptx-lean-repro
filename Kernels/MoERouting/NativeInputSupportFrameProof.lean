import Kernels.MoERouting.NativeMemoryRegimeFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem consistent_data_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (valid : d.valid p thread) (answers : d.launchAndQueries p (e.execution.oracle thread)) :
    d.leftPtr=p.score0 ∧ d.rightPtr=p.score1 ∧ d.outputPtr=p.route ∧ d.n=p.n :=
  data_parameters p thread (e.execution.oracle thread) d valid answers

theorem extended_buffer_byte_resolves (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (i : Fin p.n.toNat) (payload : Fin 4 → SymbolicByte) (j : Fin 4) :
    larger.layout ((bufferAccess p buffer i payload (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩:=
  extension.layout _ _ (MoERouting.buffer_byte_resolves p initial score0 score1 pre buffer i payload j)

theorem extended_pre_buffer_layout (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (delta : Nat) (bound : delta<4*p.n.toNat) :
    larger.layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩:=
  extension.layout _ _ (MoERouting.pre_buffer_layout p initial score0 score1 pre buffer delta bound)

theorem consistent_active_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.launchAndQueries p (e.execution.oracle thread))
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active left right read0 read1 write) :
    ∃ hi : index p thread<p.n.toNat,
      read0=bufferAccess p .score0 ⟨index p thread,hi⟩ (realBytes .f32 left) (pre.noWrap .score0) ∧
      read1=bufferAccess p .score1 ⟨index p thread,hi⟩ (realBytes .f32 right) (pre.noWrap .score1) ∧
      write=bufferAccess p .route ⟨index p thread,hi⟩
        (integerBytes 4 (routeWord left right)) (pre.noWrap .route) := by
  obtain ⟨hl,hr,hout,hn⟩:=
    consistent_data_parameters p profile initial score0 score1 pre larger extension e consistent complete thread d hd ha
  have hv:=hd.2.2.2.2
  rw [ho] at hv
  have hindex : index p thread<p.n.toNat :=
    active_index_lt p thread pre.indexNoWrap (by simpa only [hn] using hv.1)
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread pre.indexNoWrap
  refine ⟨hindex,?_,?_,?_⟩
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .score0 (index p thread)) ⟨4,by decide,realBytes .f32 left⟩ 4=.ok read0 := by
      simpa only [hl,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.1
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial score0 score1 pre thread
      .score0 ⟨index p thread,hindex⟩ (realBytes .f32 left)))
  · have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .score1 (index p thread)) ⟨4,by decide,realBytes .f32 right⟩ 4=.ok read1 := by
      simpa only [hr,hword,elementAddress,Params.pointer,Nat.mul_comm] using hv.2.2.1
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial score0 score1 pre thread
      .score1 ⟨index p thread,hindex⟩ (realBytes .f32 right)))
  · have enc : encodeInteger .w32 (routeWord left right)=⟨4,by decide,integerBytes 4 (routeWord left right)⟩ := by rfl
    have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        (elementAddress p .route (index p thread))
        ⟨4,by decide,integerBytes 4 (routeWord left right)⟩ 4=.ok write := by
      have h := hv.2.2.2
      rw [enc] at h
      simpa only [hout,hword,elementAddress,Params.pointer,Nat.mul_comm] using h
    exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial score0 score1 pre thread
      .route ⟨index p thread,hindex⟩ (integerBytes 4 (routeWord left right))))

theorem consistent_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨thread,d,left,right,read0,read1,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial score0 score1 pre larger extension e complete rf co sc id byte value h
  obtain ⟨hi,hr0,hr1,hw⟩:=consistent_active_accesses p profile initial score0 score1 pre larger extension e consistent complete
    thread d hd ha left right read0 read1 write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_physical p initial score0 score1 pre larger extension .route
    ⟨index p thread,hi⟩ (integerBytes 4 (routeWord left right)) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (allocation offset id : Nat) (notOutput : allocation≠2) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation,offset⟩ value := by
  intro h
  exact notOutput (consistent_write_allocation p profile initial score0 score1 pre larger extension e consistent complete
    rf co sc id ⟨allocation,offset⟩ value h)

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (allocation offset id : Nat) (notOutput : allocation≠2) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨allocation,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial score0 score1 pre larger extension e consistent complete
      rf co sc allocation offset w notOutput v hw
  · exact consistent_input_unwritten p profile initial score0 score1 pre larger extension e consistent complete
      rf co sc allocation offset w notOutput v hw

#print axioms consistent_input_untainted
end MoERouting.NativeFrame
