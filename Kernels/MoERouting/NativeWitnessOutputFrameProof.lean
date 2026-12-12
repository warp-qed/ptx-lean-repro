import Kernels.MoERouting.NativeWitnessGraphFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).event? id=some
      (outputEvent p thread (bufferAccess p .route ⟨index p thread,hi⟩
        (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).toByteGraph.writes
        id ⟨2,4*index p thread+j.val⟩ (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j) := by
  let access:=bufferAccess p .route ⟨index p thread,hi⟩
    (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route)
  have ht : outputEvent p thread access ∈ (witnessExecution p profile initial score0 score1 larger).threadEvents thread := by
    rw [witness_thread_events p profile initial score0 score1 pre larger extension domain thread]
    simp [ThreadData.events,witnessData,hi,access]
  have he:=raw_event_in_observed p profile initial score0 score1 pre larger extension (witnessObserved p profile initial score0 score1 pre larger domain) _
    (((witnessExecution p profile initial score0 score1 larger).event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,
    extended_buffer_byte_resolves p initial score0 score1 pre larger extension .route ⟨index p thread,hi⟩
      (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) j⟩
  change (witnessObserved p profile initial score0 score1 pre larger domain).events[id]?.bind Event.memory?=_
  rw [hid];rfl
#print axioms witness_store_event


theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (i : Fin p.n.toNat) (j : Fin 4) :
    ∃ id,((witnessObserved p profile initial score0 score1 pre larger domain).toGraph rf co sc).toByteGraph.writes
      id ⟨2,4*i.val+j.val⟩ (integerBytes 4 (routeWord (score0 i) (score1 i)) j) := by
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val:=output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  obtain ⟨id,he,hbytes⟩:=witness_store_event p profile initial score0 score1 pre larger extension domain rf co sc thread hi
  have hw:=hbytes j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hw
  exact ⟨id,by simpa only [hindex] using hw⟩


#print axioms witness_memory_cases
#print axioms witness_parameter_read_initial
#print axioms witness_output_byte_written
#print axioms witness_output_byte_written
end
end MoERouting.NativeFrame
