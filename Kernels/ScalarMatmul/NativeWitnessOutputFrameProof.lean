import Kernels.ScalarMatmul.NativeWitnessReadFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    ∃ id : Nat,((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).event? id=some
      (outputEvent p thread (34+9*p.k.toNat)
        (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.writes
        id ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ (realBytes .f32 (outputProduct p a b thread hr hc) j) := by
  let e:=witnessObserved p profile initial a b pre larger domain
  let d:=witnessData p initial a b pre thread
  let history:=witnessHistory p initial a b pre thread hr hc p.k.toNat (by omega)
  let write:=bufferAccess p .c (outputCell p thread hr hc) (historyAccumulator history) (pre.noWrap .c)
  have ho : d.outcome=.active history write := by simp [d,witnessData,hr,hc,history,write]
  have hd:=witness_data_valid p initial a b pre thread
  have ha:=witness_data_launch_arguments p initial a b pre thread
  obtain ⟨hr2,hc2,hproduct⟩:=witness_any_active_product p initial a b pre thread d hd ha history write ho
  have hcanonical : write=bufferAccess p .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) (pre.noWrap .c) := by
    dsimp only [write]
    rw [hproduct]
    rfl
  have ht : outputEvent p thread (34+9*p.k.toNat) write∈e.execution.threadEvents thread := by
    change outputEvent p thread (34+9*p.k.toNat) write∈(witnessExecution p profile initial a b pre larger).threadEvents thread
    rw [witness_thread_events p profile initial a b pre larger extension domain thread]
    change outputEvent p thread (34+9*d.parameters.k.toNat) write∈d.events p thread
    simp [ThreadData.events,ho]
  rw [hcanonical] at ht
  have he:=raw_event_in_observed p profile initial a b pre larger extension e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial a b pre larger extension .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset : Fin (4*(p.m.toNat*p.n.toNat))) :
    ∃ id : Nat,((witnessObserved p profile initial a b pre larger domain).toGraph rf co sc).toByteGraph.writes id
      ⟨2,offset.val⟩ (resultMemory p initial a b ⟨2,offset.val⟩) := by
  let cell:=offset.val/4
  have hcell : cell<p.m.toNat*p.n.toNat:=by have hi:=offset.isLt;dsimp [cell];omega
  have hn : 0<p.n.toNat:=by
    by_contra hz
    have hz : p.n.toNat=0:=by omega
    simp [hz] at hcell
  let r : Fin p.m.toNat:=⟨cell/p.n.toNat,(Nat.div_lt_iff_lt_mul hn).mpr hcell⟩
  let c : Fin p.n.toNat:=⟨cell%p.n.toNat,Nat.mod_lt _ hn⟩
  let j : Fin 4:=⟨offset.val%4,by omega⟩
  have hrp : 0<p.blockRows:=pre.geometry.2.2.2.2.1
  have hcp : 0<p.blockCols:=pre.geometry.2.2.2.1
  let thread:=outputThread p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hrow : row p thread=r.val:=output_thread_row p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hcol : col p thread=c.val:=output_thread_col p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hr : row p thread<p.m.toNat:=by rw [hrow];exact r.isLt
  have hc : col p thread<p.n.toNat:=by rw [hcol];exact c.isLt
  have hindex : (outputCell p thread hr hc).val=cell:=by
    change row p thread*p.n.toNat+col p thread=cell
    rw [hrow,hcol]
    dsimp [r,c]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div cell p.n.toNat
  have hbyte : 4*(outputCell p thread hr hc).val+j.val=offset.val:=by rw [hindex];dsimp [cell,j];omega
  obtain ⟨id,he,hwrite⟩:=witness_store_event p profile initial a b pre larger extension domain rf co sc thread hr hc
  have hw:=hwrite j
  have hresult:=witness_write_result p profile initial a b pre larger extension domain rf co sc id _ _ hw
  rw [hbyte] at hw hresult
  exact ⟨id,by simpa only [hresult] using hw⟩

#print axioms witness_store_event
#print axioms witness_output_byte_written


end
end ScalarMatmul.NativeFrame
