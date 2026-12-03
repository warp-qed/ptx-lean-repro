import Kernels.MoERouting.ParameterValueProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem scalar_bits_injective (width : Nat) : Function.Injective (Scalar.bits width) := by
  intro a b h
  cases h
  rfl

theorem consistent_data_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (hd : d.valid p thread) (ha : d.oracleAnswers (e.execution.oracle thread)) :
    d.leftPtr=p.score0 ∧ d.rightPtr=p.score1 ∧ d.outputPtr=p.route ∧ d.n=p.n := by
  refine ⟨?_,?_,?_,?_⟩
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha.1 0).trans (congrArg OracleValue.scalar hd.1)).symm.trans
      (consistent_parameter_score0 p profile initial score0 score1 pre e consistent complete thread)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha.1 1).trans (congrArg OracleValue.scalar hd.2.1)).symm.trans
      (consistent_parameter_score1 p profile initial score0 score1 pre e consistent complete thread)
  · apply scalar_bits_injective 64
    apply OracleValue.scalar.inj
    exact ((ha.1 2).trans (congrArg OracleValue.scalar hd.2.2.1)).symm.trans
      (consistent_parameter_route p profile initial score0 score1 pre e consistent complete thread)
  · apply scalar_bits_injective 32
    apply OracleValue.scalar.inj
    exact ((ha.1 3).trans (congrArg OracleValue.scalar hd.2.2.2.1)).symm.trans
      (consistent_parameter_n p profile initial score0 score1 pre e consistent complete thread)

def elementAddress (p : Params) (buffer : Buffer) (i : Nat) : BitVec 64 :=
  p.pointer buffer+BitVec.ofNat 64 (4*i)
theorem element_address_nat (p : Params) (buffer : Buffer) (i : Fin p.n.toNat)
    (hw : (p.pointer buffer).toNat+4*p.n.toNat≤2^64) :
    (elementAddress p buffer i.val).toNat=(p.pointer buffer).toNat+4*i.val := by
  have hi:=i.isLt
  have hn:=p.n.isLt
  have hoff : 4*i.val<2^64:=by omega
  have hbound : (p.pointer buffer).toNat+4*i.val<2^64:=by omega
  simp only [elementAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hoff,Nat.mod_eq_of_lt hbound]

def bufferAccess (p : Params) (buffer : Buffer) (i : Fin p.n.toNat)
    (bytes : Fin 4 → SymbolicByte)
    (hw : (p.pointer buffer).toNat+4*p.n.toNat≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global p.launch.device,elementAddress p buffer i.val,4,by decide,by
      rw [element_address_nat p buffer i hw];have hi:=i.isLt;omega⟩,bytes⟩
theorem buffer_byte_address (p : Params) (buffer : Buffer) (i : Fin p.n.toNat)
    (bytes : Fin 4 → SymbolicByte)
    (hw : (p.pointer buffer).toNat+4*p.n.toNat≤2^64) (j : Fin 4) :
    (bufferAccess p buffer i bytes hw).footprint.byteAt j=
      ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+4*i.val+j.val)⟩ := by
  simp only [bufferAccess,Footprint.byteAt,element_address_nat p buffer i hw]

theorem pre_buffer_outside (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (first second : Buffer) (different : first≠second)
    (delta : Nat) (bound : delta<4*p.n.toNat) :
    ¬((p.pointer first).toNat≤(p.pointer second).toNat+delta ∧
      (p.pointer second).toNat+delta<(p.pointer first).toNat+4*p.n.toNat) := by
  rcases pre.disjoint first second different with empty | before | after <;> omega

theorem pre_buffer_layout (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (buffer : Buffer)
    (delta : Nat) (hdelta : delta<4*p.n.toNat) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have hn:=pre.noWrap buffer
  have hmod : ((p.pointer buffer).toNat+delta)%18446744073709551616=(p.pointer buffer).toNat+delta :=
    Nat.mod_eq_of_lt (by omega)
  have hmem : (p.pointer buffer).toNat≤(p.pointer buffer).toNat+delta ∧
      (p.pointer buffer).toNat+delta<(p.pointer buffer).toNat+4*p.n.toNat := by omega
  cases buffer with
  | score0=>
    simp only [Params.pointer] at hmod hmem
    simp [memory,Params.pointer,allocation,BitVec.toNat_ofNat,hmod,hmem]
  | score1=>
    have outside:=pre_buffer_outside p initial score0 score1 pre .score0 .score1 (by decide) delta hdelta
    simp only [Params.pointer] at hmod hmem outside
    simp [memory,Params.pointer,allocation,BitVec.toNat_ofNat,hmod,hmem,outside]
  | route=>
    have outside0:=pre_buffer_outside p initial score0 score1 pre .score0 .route (by decide) delta hdelta
    have outside1:=pre_buffer_outside p initial score0 score1 pre .score1 .route (by decide) delta hdelta
    simp only [Params.pointer] at hmod hmem outside0 outside1
    simp [memory,Params.pointer,allocation,BitVec.toNat_ofNat,hmod,hmem,outside0,outside1]

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (buffer : Buffer)
    (i : Fin p.n.toNat) (bytes : Fin 4 → SymbolicByte) (j : Fin 4) :
    (memory p).layout ((bufferAccess p buffer i bytes (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  rw [buffer_byte_address]
  simpa only [Nat.add_assoc] using pre_buffer_layout p initial score0 score1 pre buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)

theorem buffer_access_valid (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin p.n.toNat)
    (bytes : Fin 4 → SymbolicByte) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,bytes⟩ 4=
      .ok (bufferAccess p buffer i bytes (pre.noWrap buffer)) := by
  have positive : 0<p.n.toNat := by have hi:=i.isLt;omega
  apply MachineState.makeMemoryAccess_of_valid (memory p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer positive]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (pre.noWrap buffer)]
    simp [Nat.add_mod,pre.aligned buffer positive]
  · intro j
    have hj : j.val<4:=j.isLt
    have hj64 : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hj64]
  · intro j
    change ((memory p).layout ((bufferAccess p buffer i bytes (pre.noWrap buffer)).footprint.byteAt j)).isSome=true
    rw [buffer_byte_resolves p initial score0 score1 pre buffer i bytes j];rfl

theorem buffer_access_physical (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (buffer : Buffer)
    (i : Fin p.n.toNat) (bytes : Fin 4 → SymbolicByte) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer i bytes (pre.noWrap buffer)).atPhysical (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=buffer_byte_resolves p initial score0 score1 pre buffer i bytes j
  exact ⟨j,Option.some.inj (hl.symm.trans hr),hv.symm⟩

#print axioms consistent_data_parameters
#print axioms element_address_nat
#print axioms pre_buffer_outside
#print axioms pre_buffer_layout
#print axioms buffer_byte_resolves
#print axioms buffer_access_valid
#print axioms buffer_access_physical
end MoERouting
