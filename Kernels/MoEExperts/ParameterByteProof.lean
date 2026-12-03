import Kernels.MoEExperts.ParameterGraphProof
namespace MoEExperts
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
theorem consistent_parameter_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      e.execution.oracle thread slot.val=.scalar value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      ∀ i : Fin encoded.size,encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  obtain ⟨value,encoded,hsize,id,ho,ht,he,hid,hreads⟩ :=
    complete_parameter_read_in_graph p profile initial e consistent.1 complete w.rf w.co w.sc thread slot
  refine ⟨value,encoded,hsize,ho,ht,he,?_⟩
  intro i
  have huntainted:=parameter_untainted p profile initial e w.rf w.co w.sc
    (w.cause e) (slotOffset slot+i.val) id
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) (hreads i) huntainted
    (fun write written=>parameter_unwritten p profile initial e w.rf w.co w.sc
      (slotOffset slot+i.val) write written)


#print axioms consistent_parameter_bytes
end MoEExperts
