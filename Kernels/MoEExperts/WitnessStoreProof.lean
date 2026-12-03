import Kernels.MoEExperts.WitnessReadCasesProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ id,((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).event? id=
      some (outputEvent p thread (canonicalOutputClock p routes thread pre.expertGrids hr)
        (outputAccess p initial routes inputs weights pre thread hr hc)) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes
        id (outputByte p thread pre.expertGrids j)
        (realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc) j):=by
  let d:=witnessData p initial routes inputs weights pre thread
  have valid:=witness_data_valid p initial routes inputs weights pre thread
  have active : d.hasOutput:=by
    by_cases selected : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids <;>
      simp [d,witnessData,hr,hc,selected,ThreadData.hasOutput]
  obtain ⟨access,actual,member⟩:=data_output_access p thread d
    (witnessOracle p routes inputs weights pre.expertGrids thread) valid active
  have activeRow : rowInactive p thread p.arena.n=false:=by
    rw [row_inactive_nat p thread pre.rowNoWrap];exact decide_eq_false (by omega)
  have activeCol : colInactive p thread p.arena.h=false:=by
    rw [col_inactive_nat p thread pre.columnNoWrap];exact decide_eq_false (by omega)
  obtain ⟨hi,same⟩:=valid_output_access p initial routes inputs weights pre thread d.outputValue access activeRow activeCol actual
  have payload : d.outputValue=expectedOutput p routes inputs weights thread pre.expertGrids hr hc:=
    witness_data_value p initial routes inputs weights pre thread hr hc
  rw [payload] at same
  have canonical : access=outputAccess p initial routes inputs weights pre thread hr hc:=same
  have clock : d.outputClock=canonicalOutputClock p routes thread pre.expertGrids hr:=
    witness_data_clock p initial routes inputs weights pre thread hr hc
  have rawMember : outputEvent p thread d.outputClock access∈
      (witnessExecution p profile initial routes inputs weights pre).threadEvents thread:=by
    rw [witness_thread_events p profile initial routes inputs weights pre thread]
    exact member
  rw [canonical,clock] at rawMember
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (ScalarMemoryRegime.raw_event_in_observed (kernel p profile initial)
    (graphContext p profile initial) (witnessObserved p profile initial routes inputs weights pre) _
    (((witnessExecution p profile initial routes inputs weights pre).event_mem _).mpr ⟨thread,rawMember⟩))
  refine ⟨id,event,?_⟩
  intro j
  let a:=outputAccess p initial routes inputs weights pre thread hr hc
  have layout : (memory p).layout (a.footprint.byteAt j)=some (outputByte p thread pre.expertGrids j):=by
    have resolved:=buffer_byte_resolves p initial routes inputs weights pre (outputBuffer p thread pre.expertGrids)
      (outputCell p thread pre.expertGrids hr hc)
      (realBytes .f32 (expectedOutput p routes inputs weights thread pre.expertGrids hr hc)) j
    simpa only [a,outputAccess,output_buffer_allocation,outputCell,outputByte] using resolved
  refine ⟨outputOperation p thread a,?_,a,rfl,a.footprint.byteAt j,MemoryAccess.atAddress_byteAt a j,layout⟩
  change (witnessObserved p profile initial routes inputs weights pre).events[id]?.bind Event.memory?=_
  rw [event];rfl

theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (expert : Fin 2) (i : Fin p.arena.n.toNat) (j : Fin p.arena.h.toNat) (byte : Fin 4) :
    ∃ id,((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes id
      ⟨7+expert.val,4*(i.val*p.arena.h.toNat+j.val)+byte.val⟩
      (realBytes .f32 (MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat (routes i) expert (inputs i) weights j) byte):=by
  let thread:=outputThread p initial routes inputs weights pre expert i j
  have rowEq : row p thread=i.val:=output_thread_row p initial routes inputs weights pre expert i j
  have colEq : col p thread=j.val:=output_thread_col p initial routes inputs weights pre expert i j
  have expertEq : expertIndex p thread pre.expertGrids=expert:=output_thread_expert p initial routes inputs weights pre expert i j
  have hr : row p thread<p.arena.n.toNat:=by rw [rowEq];exact i.isLt
  have hc : col p thread<p.arena.h.toNat:=by rw [colEq];exact j.isLt
  obtain ⟨id,event,written⟩:=witness_store_event p profile initial routes inputs weights pre rf co sc thread hr hc
  have result:=written byte
  have ri : (⟨row p thread,hr⟩ : Fin p.arena.n.toNat)=i:=Fin.ext rowEq
  have cj : (⟨col p thread,hc⟩ : Fin p.arena.h.toNat)=j:=Fin.ext colEq
  dsimp only [outputByte,expectedOutput] at result
  rw [ri,cj,expertEq] at result
  exact ⟨id,by simpa only [rowEq,colEq] using result⟩

theorem witness_output_offset_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (expert : Fin 2) (offset : Fin (4*(p.arena.n.toNat*p.arena.h.toNat))) :
    ∃ id,((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes id
      ⟨7+expert.val,offset.val⟩ (resultMemory p initial routes inputs weights ⟨7+expert.val,offset.val⟩):=by
  have bound : offset.val/4<p.arena.n.toNat*p.arena.h.toNat:=by have h:=offset.isLt;omega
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
  obtain ⟨id,written⟩:=witness_output_byte_written p profile initial routes inputs weights pre rf co sc expert i j byte
  have result:=resultMemory_output p initial routes inputs weights expert i j byte
  rw [physical] at written result
  exact ⟨id,by rw [result];exact written⟩

theorem observation_output_bound (p : Params) (site : GlobalObservationSite) (member : site∈observationSites p)
    (output : site.physical.allocation=7 ∨ site.physical.allocation=8) :
    site.physical.offset<4*(p.arena.n.toNat*p.arena.h.toNat):=by
  change site∈p.arena.sites at member
  obtain ⟨buffer,_,inside⟩:=List.mem_flatMap.mp member
  obtain ⟨delta,_,rfl⟩:=List.mem_map.mp inside
  fin_cases buffer <;> simp [MoEPipeline.Arena.site,MoEPipeline.allocation] at output
  all_goals simpa [MoEPipeline.Arena.site,MoEPipeline.Arena.byteLength,Nat.mul_assoc] using delta.isLt

#print axioms witness_store_event
#print axioms witness_output_byte_written
#print axioms witness_output_offset_written
#print axioms observation_output_bound
end MoEExperts
