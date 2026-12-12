import Kernels.ScalarMatmul.NativeWitnessInventoryFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness_event_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).event? id=some event) :
    event=⟨.boundary (geometry p).launch,.boundary .kernelStart⟩ ∨
    (∃ thread,event ∈ (witnessData p initial a b pre thread).events p thread) ∨
    event=⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ ∨
    (∃ site ∈ domain.sites,event=
      observerEvent (geometry p).launch site (resultMemory p initial a b site.physical)) := by
  have hm : event ∈ (witnessObserved p profile initial a b pre larger domain).events:=List.mem_of_getElem? he
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hm
  rcases hm with ((hstart | hraw)|hend)|hobs
  · exact Or.inl hstart
  · obtain ⟨thread,ht⟩:=((witnessObserved p profile initial a b pre larger domain).execution.event_mem event).mp hraw
    change event ∈ (witnessExecution p profile initial a b pre larger).threadEvents thread at ht
    rw [witness_thread_events p profile initial a b pre larger extension domain thread] at ht
    exact Or.inr (Or.inl ⟨thread,ht⟩)
  · exact Or.inr (Or.inr (Or.inl hend))
  · obtain ⟨site,hs,rfl⟩:=List.mem_map.mp hobs
    exact Or.inr (Or.inr (Or.inr ⟨site,hs,rfl⟩))

theorem witness_event_basic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (he : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).event? id=some event) :
    PlainEvent event ∧ event.ownershipOK ∧ event.hasRelease=false := by
  rcases witness_event_partition p profile initial a b pre larger extension domain rf co sc id event he with
    rfl | ⟨thread,ht⟩ | rfl | ⟨site,hs,rfl⟩
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · exact data_events_basic p thread _ event ht
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease]
  · simp [PlainEvent,Event.ownershipOK,Event.memory?,Event.hasRelease,observerEvent,EventOrigin.participant]
#print axioms witness_event_basic



#print axioms data_events_basic

theorem witness_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat)
      (hc : col p thread<p.n.toNat) (j : Fin 4),
      ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).event? id=some
        (outputEvent p thread (34+9*p.k.toNat)
          (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))) ∧
      byte=⟨2,4*(outputCell p thread hr hc).val+j.val⟩ ∧
      value=realBytes .f32 (outputProduct p a b thread hr hc) j := by
  obtain ⟨thread,d,history,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial a b pre larger extension (witnessObserved p profile initial a b pre larger domain)
      (witness_execution_complete p profile initial a b pre larger extension) rf co sc id byte value h
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=witness_any_data_parameters p a b thread d ha
  obtain ⟨hr,hc,hi,hwrite⟩:=witness_any_active_output_access p initial a b pre thread d hd ha history write ho
  obtain ⟨hr2,hc2,hproduct⟩:=witness_any_active_product p initial a b pre thread d hd ha history write ho
  have hcanonical : write=bufferAccess p .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) (pre.noWrap .c) := by
    simpa only [hproduct,outputCell,outputProduct] using hwrite
  rw [hcanonical,hk] at hevent
  rw [hcanonical] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre larger extension .c
    (outputCell p thread hr hc) (outputProduct p a b thread hr hc) byte value hphysical
  exact ⟨thread,hr,hc,j,hevent,hbyte,hvalue⟩

theorem witness_writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) (byte : PhysicalByte) (vx vy : SymbolicByte)
    (hx : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.writes x byte vx)
    (hy : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.writes y byte vy) :
    x=y ∧ vx=vy := by
  obtain ⟨tx,hrx,hcx,jx,hex,hbx,hvx⟩:=witness_write_cases p profile initial a b pre larger extension domain rf co sc x byte vx hx
  obtain ⟨ty,hry,hcy,jy,hey,hby,hvy⟩:=witness_write_cases p profile initial a b pre larger extension domain rf co sc y byte vy hy
  have hoff:=congrArg PhysicalByte.offset (hbx.symm.trans hby)
  have ht : tx=ty := by
    apply output_cell_injective p tx ty hcx hcy
    have hjx:=jx.isLt
    have hjy:=jy.isLt
    change 4*(row p tx*p.n.toNat+col p tx)+jx.val=
      4*(row p ty*p.n.toNat+col p ty)+jy.val at hoff
    omega
  subst ty
  have hj : jx=jy := Fin.ext (by
    change 4*(outputCell p tx hrx hcx).val+jx.val=4*(outputCell p tx hrx hcx).val+jy.val at hoff
    omega)
  subst jy
  constructor
  · apply witness_program_points_unique p profile initial a b pre larger extension domain rf co sc x y
      ⟨(geometry p).threadId tx,34+9*p.k.toNat,0,0⟩
    · simp [ExecutionGraph.programPoint,hex,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hey,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact hvx.trans hvy.symm

theorem witness_write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial a b byte := by
  obtain ⟨thread,hr,hc,j,he,hbyte,hvalue⟩:=witness_write_cases p profile initial a b pre larger extension domain rf co sc id byte value h
  have hi : (outputCell p thread hr hc).val<p.m.toNat*p.n.toNat := (outputCell p thread hr hc).isLt
  have hj:=j.isLt
  have hb : 4*(outputCell p thread hr hc).val+j.val<4*(p.m.toNat*p.n.toNat):=by omega
  rw [hbyte,hvalue]
  simp only [resultMemory,ite_true,dif_pos hb]
  exact (matrix_byte_at_cell p.m.toNat p.n.toNat (product p a b)
    ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j hb).symm

#print axioms witness_write_cases
#print axioms witness_writes_unique
#print axioms witness_write_result


end
end ScalarMatmul.NativeFrame
