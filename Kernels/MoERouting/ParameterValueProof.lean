import Kernels.MoERouting.MemoryRegimeProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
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
  have huntainted:=complete_parameter_untainted p profile initial e complete w.rf w.co w.sc
    (w.cause e) (slotOffset slot+i.val) id
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) (hreads i) huntainted
    (fun write written=>complete_parameter_unwritten p profile initial e complete w.rf w.co w.sc
      (slotOffset slot+i.val) write written)

theorem pre_parameter_score0 (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 8) :
    initial ⟨3,i.val⟩=integerBytes 8 p.score0 i := by
  have hi:=i.isLt
  have h8 :  (i.val<8) := by omega
  have h16 :  (i.val<16) := by omega
  have h24 :  (i.val<24) := by omega
  have h:=pre.parameters ⟨i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem pre_parameter_score1 (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 8) :
    initial ⟨3,8+i.val⟩=integerBytes 8 p.score1 i := by
  have hi:=i.isLt
  have h8 : ¬(8+i.val<8) := by omega
  have h16 :  (8+i.val<16) := by omega
  have h24 :  (8+i.val<24) := by omega
  have h:=pre.parameters ⟨8+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem pre_parameter_route (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 8) :
    initial ⟨3,16+i.val⟩=integerBytes 8 p.route i := by
  have hi:=i.isLt
  have h8 : ¬(16+i.val<8) := by omega
  have h16 : ¬(16+i.val<16) := by omega
  have h24 :  (16+i.val<24) := by omega
  have h:=pre.parameters ⟨16+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem pre_parameter_n (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 4) :
    initial ⟨3,24+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h8 : ¬(24+i.val<8) := by omega
  have h16 : ¬(24+i.val<16) := by omega
  have h24 : ¬(24+i.val<24) := by omega
  have h:=pre.parameters ⟨24+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem consistent_parameter_score0 (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 0=.scalar (.bits 64 p.score0) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 0
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.score0 := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨3,i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_score0 p initial score0 score1 pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_score1 (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 1=.scalar (.bits 64 p.score1) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 1
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.score1 := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨3,8+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_score1 p initial score0 score1 pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_route (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 2=.scalar (.bits 64 p.route) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 2
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.route := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨3,16+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_route p initial score0 score1 pre i)
  simpa [hvalue] using ho

theorem consistent_parameter_n (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 3=.scalar (.bits 32 p.n) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 3
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.n := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨3,24+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_n p initial score0 score1 pre i)
  simpa [hvalue] using ho

#print axioms consistent_parameter_bytes
#print axioms consistent_parameter_score0
#print axioms consistent_parameter_score1
#print axioms consistent_parameter_route
#print axioms consistent_parameter_n
end MoERouting
