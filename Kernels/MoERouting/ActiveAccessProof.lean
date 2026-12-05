import Kernels.MoERouting.BufferAccessProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem active_index_lt (p : Params) (thread : ThreadCoord (geometry p))
    (hbound : p.grid*p.block≤2^32) (hi : inactive p thread p.n=false) :
    index p thread<p.n.toNat := by
  have hword : (indexWord p thread).toNat=index p thread :=
    index_word_no_wrap p thread hbound
  change decide (p.n.toNat≤(indexWord p thread).toNat)=false at hi
  have hn : ¬p.n.toNat≤(indexWord p thread).toNat := of_decide_eq_false hi
  omega

theorem consistent_active_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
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
    consistent_data_parameters p profile initial score0 score1 pre e consistent complete thread d hd ha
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
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨thread,d,left,right,read0,read1,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc id byte value h
  obtain ⟨hi,hr0,hr1,hw⟩:=consistent_active_accesses p profile initial score0 score1 pre e consistent complete
    thread d hd ha left right read0 read1 write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial score0 score1 pre .route
    ⟨index p thread,hi⟩ (integerBytes 4 (routeWord left right)) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (allocation offset id : Nat) (notOutput : allocation≠2) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation,offset⟩ value := by
  intro h
  exact notOutput (consistent_write_allocation p profile initial score0 score1 pre e consistent complete
    rf co sc id ⟨allocation,offset⟩ value h)

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (allocation offset id : Nat) (notOutput : allocation≠2) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨allocation,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial score0 score1 pre e consistent complete
      rf co sc allocation offset w notOutput v hw
  · exact consistent_input_unwritten p profile initial score0 score1 pre e consistent complete
      rf co sc allocation offset w notOutput v hw

#print axioms active_index_lt
#print axioms consistent_active_accesses
#print axioms consistent_write_allocation
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted
end MoERouting
