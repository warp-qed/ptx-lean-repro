
import Kernels.FlashAttention.WitnessEventProof
namespace FlashAttention.Witness
open PTX.Model

noncomputable def parameterEncoding (p : Params) (alpha : ℝ) (slot : ParameterSlot) : EncodedScalar :=
  match slot.val with
  | 0=>⟨8,by decide,integerBytes 8 p.q⟩
  | 1=>⟨8,by decide,integerBytes 8 p.k⟩
  | 2=>⟨8,by decide,integerBytes 8 p.v⟩
  | 3=>⟨8,by decide,integerBytes 8 p.o⟩
  | 4=>⟨4,by decide,integerBytes 4 p.m⟩
  | 5=>⟨4,by decide,integerBytes 4 p.n⟩
  | 6=>⟨4,by decide,integerBytes 4 p.d⟩
  | _=>⟨4,by decide,realBytes .f32 (alpha/Real.log 2)⟩

theorem parameter_encoding_exact (p : Params) (alpha : ℝ) (slot : ParameterSlot) :
    encodeMemoryValue (slotType slot) (parameterExpectedValue p alpha slot)=some (parameterEncoding p alpha slot) := by
  fin_cases slot <;> rfl

theorem encoded_parameter_payload (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (slot : ParameterSlot) (encoded : EncodedScalar)
    (encoding : encodeMemoryValue (slotType slot) (parameterExpectedValue p alpha slot)=some encoded)
    (i : Fin encoded.size) : encoded.bytes i=initial ⟨4,slotOffset slot+i.val⟩ := by
  have equal : encoded=parameterEncoding p alpha slot:=
    Option.some.inj (encoding.symm.trans (parameter_encoding_exact p alpha slot))
  subst encoded
  fin_cases slot
  · exact (pre_parameter_q p initial q k v alpha pre i).symm
  · exact (pre_parameter_k p initial q k v alpha pre i).symm
  · exact (pre_parameter_v p initial q k v alpha pre i).symm
  · exact (pre_parameter_o p initial q k v alpha pre i).symm
  · exact (pre_parameter_m p initial q k v alpha pre i).symm
  · exact (pre_parameter_n p initial q k v alpha pre i).symm
  · exact (pre_parameter_d p initial q k v alpha pre i).symm
  · exact (pre_parameter_scale p initial q k v alpha pre i).symm

theorem parameter_read_initial (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (slot : ParameterSlot) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (parameterAccess p slot (parameterArguments p alpha slot).encoded (parameterArguments p alpha slot).size).atPhysical
      (memory (initial:=initial) p).layout byte value) : byte.allocation≠3 ∧ value=initial byte := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp physical
  have resolves:=parameter_byte_resolves (initial:=initial) p slot (parameterArguments p alpha slot).encoded (parameterArguments p alpha slot).size i
  have byteEq : byte=⟨4,slotOffset slot+i.val⟩:=Option.some.inj (hl.symm.trans resolves)
  rw [byteEq]
  exact ⟨by change (4 : Nat)≠3;decide,hv.symm.trans (encoded_parameter_payload p initial q k v alpha pre slot
    (parameterArguments p alpha slot).encoded (parameterArguments p alpha slot).encoding i)⟩

theorem q_read_initial (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (row : Fin p.m.toNat) (d : Fin p.d.toNat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p .q ⟨row.val*p.d.toNat+d.val,matrix_cell_lt row.isLt d.isLt⟩
      (q row d) (pre.noWrap .q)).atPhysical (memory (initial:=initial) p).layout byte value) :
    byte.allocation≠3 ∧ value=initial byte := by
  obtain ⟨i,byteEq,valueEq⟩:=buffer_access_physical p initial q k v alpha pre .q
    ⟨row.val*p.d.toNat+d.val,matrix_cell_lt row.isLt d.isLt⟩ (q row d) byte value physical
  rw [byteEq]
  exact ⟨by simp [allocation],valueEq.trans (pre_q_cell_bytes p initial q k v alpha pre row d i).symm⟩

theorem k_read_initial (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (key : Fin p.n.toNat) (d : Fin p.d.toNat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p .k ⟨key.val*p.d.toNat+d.val,matrix_cell_lt key.isLt d.isLt⟩
      (k key d) (pre.noWrap .k)).atPhysical (memory (initial:=initial) p).layout byte value) :
    byte.allocation≠3 ∧ value=initial byte := by
  obtain ⟨i,byteEq,valueEq⟩:=buffer_access_physical p initial q k v alpha pre .k
    ⟨key.val*p.d.toNat+d.val,matrix_cell_lt key.isLt d.isLt⟩ (k key d) byte value physical
  rw [byteEq]
  exact ⟨by simp [allocation],valueEq.trans (pre_k_cell_bytes p initial q k v alpha pre key d i).symm⟩

theorem v_read_initial (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (key : Fin p.n.toNat) (col : Fin p.d.toNat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (bufferAccess p .v ⟨key.val*p.d.toNat+col.val,matrix_cell_lt key.isLt col.isLt⟩
      (v key col) (pre.noWrap .v)).atPhysical (memory (initial:=initial) p).layout byte value) :
    byte.allocation≠3 ∧ value=initial byte := by
  obtain ⟨i,byteEq,valueEq⟩:=buffer_access_physical p initial q k v alpha pre .v
    ⟨key.val*p.d.toNat+col.val,matrix_cell_lt key.isLt col.isLt⟩ (v key col) byte value physical
  rw [byteEq]
  exact ⟨by simp [allocation],valueEq.trans (pre_v_cell_bytes p initial q k v alpha pre key col i).symm⟩

theorem event_case_read_initial (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (classification : EventCase p initial q k v alpha pre thread event)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (byte : PhysicalByte) (value : SymbolicByte)
    (eventMemory : event.memory?=some operation) (read : operation.read=some access)
    (physical : access.atPhysical (memory (initial:=initial) p).layout byte value) :
    byte.allocation≠3 ∧ value=initial byte := by
  cases classification with
  | start=>cases eventMemory
  | parameter slot=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    have accessEq:=Option.some.inj read
    subst access
    exact parameter_read_initial p initial q k v alpha pre slot byte value physical
  | qLoad hr hc key d=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    have accessEq:=Option.some.inj read
    subst access
    exact q_read_initial p initial q k v alpha pre ⟨row p thread,hr⟩ d byte value physical
  | kLoad hr hc key d=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    have accessEq:=Option.some.inj read
    subst access
    exact k_read_initial p initial q k v alpha pre key d byte value physical
  | vLoad hr hc key=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    have accessEq:=Option.some.inj read
    subst access
    exact v_read_initial p initial q k v alpha pre key ⟨col p thread,hc⟩ byte value physical
  | output hr hc=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    cases read
  | rowExit=>cases eventMemory
  | colExit=>cases eventMemory
  | activeExit=>cases eventMemory

#print axioms parameter_encoding_exact
#print axioms encoded_parameter_payload
#print axioms parameter_read_initial
#print axioms q_read_initial
#print axioms k_read_initial
#print axioms v_read_initial
#print axioms event_case_read_initial

/-- Every read on the exact observed witness graph is either a raw initialized
input/parameter read or one of the constructed global Observer reads. -/
theorem observed_read_partition (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (read : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (byte.allocation≠3 ∧ value=initial byte) ∨
    ∃ site∈observationSites p,
      ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=
        some (observerEvent (geometry p).launch site (resultMemory p initial q k v alpha site.physical)) ∧
      byte=site.physical ∧ value=resultMemory p initial q k v alpha byte := by
  obtain ⟨operation,eventMemory,access,readSlot,physical⟩:=read
  rcases graph_memory_cases p profile initial (observed p profile initial q k v alpha pre)
      rf co sc id operation eventMemory with
    ⟨thread,event,member,eventAt,memoryAt⟩ | ⟨site,hs,rfl,eventAt⟩
  · change event∈(execution p profile initial q k v alpha).threadEvents thread at member
    have classification:=execution_event_classified p profile initial q k v alpha pre thread event member
    exact Or.inl (event_case_read_initial p initial q k v alpha pre thread event classification
      operation access byte value memoryAt readSlot physical)
  · have accessEq:=Option.some.inj readSlot
    subst access
    have facts:=observer_access_physical_unique (memory (initial:=initial) p).layout site
      (resultMemory p initial q k v alpha site.physical) byte value
      ((observed p profile initial q k v alpha pre).domain.resolved site hs) physical
    exact Or.inr ⟨site,hs,eventAt,facts.1,by simpa only [facts.1] using facts.2⟩

#print axioms observed_read_partition

end FlashAttention.Witness
