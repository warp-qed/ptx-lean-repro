import Kernels.Elementwise.NativeWitnessOrderFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness_store_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).event? id=some
      (outputEvent p thread (bufferAccess p .y ⟨index p thread,hi⟩
        (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∧
      ∀ j : Fin 4,((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.writes
        id ⟨1,4*index p thread+j.val⟩ (realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j) := by
  let access:=bufferAccess p .y ⟨index p thread,hi⟩
    (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y)
  have ht : outputEvent p thread access ∈ (witnessExecution p profile initial xs alpha beta larger).threadEvents thread := by
    rw [witness_thread_events p profile initial xs alpha beta pre larger extension domain thread]
    simp [ThreadData.events,witnessData,hi,access]
  have he:=raw_event_in_observed p profile initial xs alpha beta pre larger extension (witnessObserved p profile initial xs alpha beta pre larger domain) _
    (((witnessExecution p profile initial xs alpha beta larger).event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,
    extended_buffer_byte_resolves p initial xs alpha beta pre larger extension .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) j⟩
  change (witnessObserved p profile initial xs alpha beta pre larger domain).events[id]?.bind Event.memory?=_
  rw [hid];rfl
#print axioms witness_memory_cases
#print axioms witness_parameter_payload
#print axioms witness_parameter_read_initial
#print axioms witness_store_event


theorem witness_output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (i : Fin p.n.toNat) (j : Fin 4) :
    ∃ id,((witnessObserved p profile initial xs alpha beta pre larger domain).toGraph rf co sc).toByteGraph.writes
      id ⟨1,4*i.val+j.val⟩ (realBytes .f32 (alpha*xs i+beta) j) := by
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val:=output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  obtain ⟨id,he,hbytes⟩:=witness_store_event p profile initial xs alpha beta pre larger extension domain rf co sc thread hi
  have hw:=hbytes j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hw
  exact ⟨id,by simpa only [hindex] using hw⟩

#print axioms witness_output_byte_written
end Elementwise.NativeFrame
