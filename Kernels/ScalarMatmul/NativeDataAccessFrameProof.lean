import Kernels.ScalarMatmul.NativeMemoryRegimeFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem consistent_data_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (ha : d.LaunchArguments p) :
    d.parameters.aPtr=p.a ∧ d.parameters.bPtr=p.b ∧ d.parameters.cPtr=p.c ∧
    d.parameters.m=p.m ∧ d.parameters.n=p.n ∧ d.parameters.k=p.k := by
  exact data_launch_parameters p d ha

#print axioms consistent_data_parameters

theorem consistent_active_output_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (e.execution.oracle thread)) (ha : d.LaunchArguments p)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
      (hi : row p thread*p.n.toNat+col p thread<p.elements .c),
      write=bufferAccess p .c ⟨row p thread*p.n.toNat+col p thread,hi⟩
        (historyAccumulator history) (pre.noWrap .c) := by
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre larger extension e consistent complete thread d ha
  have valid:=hd
  simp only [ThreadData.Valid,ho] at valid
  obtain ⟨hrow,hcol,hlen,hhistory,hwrite⟩:=valid
  rw [hm] at hrow
  rw [hn] at hcol
  have hr:=active_row_lt p thread pre.rowNoWrap hrow
  have hc:=active_col_lt p thread pre.colNoWrap hcol
  have hi : row p thread*p.n.toNat+col p thread<p.elements .c :=
    matrix_cell_lt hr hc
  refine ⟨hr,hc,hi,?_⟩
  have hactual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p .c (row p thread*p.n.toNat+col p thread))
      ⟨4,by decide,realBytes .f32 (historyAccumulator history)⟩ 4=.ok write := by
    simpa only [RawParameters.finalAddress,RawParameters.stride,hpc,hn,
      output_pointer_closed p thread pre.rowNoWrap pre.colNoWrap] using hwrite
  exact Except.ok.inj (hactual.symm.trans (buffer_access_valid p initial a b pre thread
    .c ⟨row p thread*p.n.toNat+col p thread,hi⟩ (historyAccumulator history)))

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (i : Fin (p.elements buffer)) (stored : ℝ) (j : Fin 4) :
    larger.layout ((bufferAccess p buffer i stored (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ :=
  extension.layout _ _ (ScalarMatmul.buffer_byte_resolves p initial a b pre buffer i stored j)

theorem buffer_access_physical (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (i : Fin (p.elements buffer)) (x : ℝ) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p buffer i x (pre.noWrap buffer)).atPhysical larger.layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=realBytes .f32 x j := by
  obtain ⟨j,mapped,payload⟩ := (MemoryAccess.atPhysical_iff_index _ _ _ _).mp physical
  have fixed := buffer_byte_resolves p initial a b pre larger extension buffer i x j
  exact ⟨j,Option.some.inj (mapped.symm.trans fixed),payload.symm⟩

theorem consistent_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨thread,d,history,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial a b pre larger extension e complete rf co sc id byte value h
  obtain ⟨hr,hc,hi,hw⟩:=consistent_active_output_access p profile initial a b pre larger extension e consistent complete
    thread d hd ha history write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre larger extension .c
    ⟨row p thread*p.n.toNat+col p thread,hi⟩ (historyAccumulator history) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (alloc : Nat) (halloc : alloc≠2) (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨alloc,offset⟩ value := by
  intro h
  exact halloc (consistent_write_allocation p profile initial a b pre larger extension e consistent complete
    rf co sc id ⟨alloc,offset⟩ value h)

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (alloc : Nat) (halloc : alloc≠2) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨alloc,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial a b pre larger extension e consistent complete rf co sc alloc halloc offset w v hw
  · exact consistent_input_unwritten p profile initial a b pre larger extension e consistent complete rf co sc alloc halloc offset w v hw

#print axioms active_row_lt
#print axioms active_col_lt
#print axioms matrix_cell_lt
#print axioms consistent_active_output_access
#print axioms buffer_access_physical
#print axioms consistent_write_allocation
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted


end
end ScalarMatmul.NativeFrame
