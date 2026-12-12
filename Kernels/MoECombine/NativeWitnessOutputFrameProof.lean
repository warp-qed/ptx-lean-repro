import Kernels.MoECombine.NativeWitnessGraphFrameProof
namespace MoECombine.NativeFrame
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ id,((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).event? id=
      some (outputEvent p thread (canonicalAccess p initial first second pre thread hr hc 2)) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes
        id ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
          second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j) := by
  let access:=canonicalAccess p initial first second pre thread hr hc 2
  have member : outputEvent p thread access∈(witnessExecution p profile initial first second larger).threadEvents thread:=by
    rw [witness_thread_events p profile initial first second pre larger extension domain thread]
    simp [ThreadData.events,witnessData,hr,hc,access,canonicalAccess,matrixValue]
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial first second pre larger extension (witnessObserved p profile initial first second pre larger domain) _
    (((witnessExecution p profile initial first second larger).event_mem _).mpr ⟨thread,member⟩))
  refine ⟨id,event,?_⟩
  intro j
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,extended_buffer_byte_resolves p initial first second pre larger extension 2
      ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
      (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
        second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) j⟩
  change (witnessObserved p profile initial first second pre larger domain).events[id]?.bind Event.memory?=_
  rw [event];rfl

theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    ∃ id,((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes id
      ⟨9,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩ (realBytes .f32 (first i j+second i j) byte) := by
  let thread:=outputThread p initial first second pre i j
  have rowEq : row p thread=i.val:=output_thread_row p initial first second pre i j
  have colEq : col p thread=j.val:=output_thread_col p initial first second pre i j
  have hr : row p thread<p.arena.n.toNat:=by rw [rowEq];exact i.isLt
  have hc : col p thread<p.arena.h.toNat:=by rw [colEq];exact j.isLt
  obtain ⟨id,event,written⟩:=witness_store_event p profile initial first second pre larger extension domain rf co sc thread hr hc
  have result:=written byte
  have ri : (⟨row p thread,hr⟩ : Fin p.arena.n.toNat)=i:=Fin.ext rowEq
  have cj : (⟨col p thread,hc⟩ : Fin p.arena.h.toNat)=j:=Fin.ext colEq
  rw [ri,cj] at result
  exact ⟨id,by simpa only [rowEq,colEq] using result⟩

theorem witness_output_offset_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (offset : Fin (4*elements p)) :
    ∃ id,((witnessObserved p profile initial first second pre larger domain).toGraph rf co sc).toByteGraph.writes id
      ⟨9,offset.val⟩ (resultMemory p initial first second ⟨9,offset.val⟩) := by
  have bound : offset.val/4<p.arena.n.toNat*p.arena.h.toNat:=by
    have h:=offset.isLt
    change offset.val<4*(p.arena.n.toNat*p.arena.h.toNat) at h
    omega
  have positive : 0<p.arena.h.toNat:=by
    have product : 0<p.arena.n.toNat*p.arena.h.toNat:=by omega
    exact Nat.pos_of_mul_pos_left product
  let i : Fin p.arena.n.toNat:=⟨(offset.val/4)/p.arena.h.toNat,(Nat.div_lt_iff_lt_mul positive).mpr bound⟩
  let j : Fin p.arena.h.toNat:=⟨(offset.val/4)%p.arena.h.toNat,Nat.mod_lt _ positive⟩
  let byte : Fin 4:=⟨offset.val%4,by omega⟩
  have cell : i.val*p.arena.h.toNat+j.val=offset.val/4:=by
    dsimp [i,j]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (offset.val/4) p.arena.h.toNat
  have physical : 4*(i.val*p.arena.h.toNat+j.val)+byte.val=offset.val:=by
    rw [cell]
    dsimp [byte]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div offset.val 4
  obtain ⟨id,written⟩:=witness_output_byte_written p profile initial first second pre larger extension domain rf co sc i j byte
  have result:=resultMemory_output p initial first second i j byte
  rw [physical] at written result
  exact ⟨id,by rw [result];exact written⟩

#print axioms witness_store_event
#print axioms witness_output_byte_written
#print axioms witness_output_offset_written
end MoECombine.NativeFrame
