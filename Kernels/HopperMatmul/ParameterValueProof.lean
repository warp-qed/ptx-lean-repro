import Kernels.HopperMatmul.ParameterReadGraphProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Conditional value recovery on the SAME actual graph and witness.
EnabledMemoryLaws is an explicit intermediate obligation; it is not inserted
into Pre or Consistent, and noMixedSizeRace is not assumed proved here. -/
theorem parameter_bytes_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot),
      e.execution.oracle thread slot.val=.scalar value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      ∀ i : Fin encoded.size,encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  obtain ⟨value,encoded,size,id,answer,typed,encoding,found,reads⟩:=
    complete_parameter_read_in_graph p profile initial e admission complete w.rf w.co w.sc thread slot
  refine ⟨value,encoded,size,answer,typed,encoding,?_⟩
  intro i
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨3,slotOffset slot+i.val⟩ (encoded.bytes i) (reads i)
    (parameter_untainted p profile initial e w complete _ id)
    (fun write written=>parameter_unwritten p profile initial e w complete _ write written)

#print axioms parameter_bytes_of_enabled_witness

theorem pre_parameter_mapA (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,0+i.val⟩=integerBytes 8 p.mapA i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨0+i.val,by omega⟩
  have h8 : 0+i.val<8 := by omega
  have h16 : 0+i.val<16 := by omega
  have h24 : 0+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_mapA_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 0=.scalar (.bits 64 p.mapA) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 0
  obtain ⟨bits,rfl⟩:=unsigned_parameter_shape .w64 value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.mapA := by
    apply integerBytes_injective 8
    intro i
    have hb : integerBytes 8 bits i=initial ⟨3,0+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_mapA p initial a b pre i)
  norm_num [Fin.val_ofNat,IntegerWidth.bits] at ho
  subst bits
  exact ho

#print axioms pre_parameter_mapA
#print axioms parameter_mapA_of_enabled_witness

theorem pre_parameter_mapB (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,8+i.val⟩=integerBytes 8 p.mapB i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨8+i.val,by omega⟩
  have h8 : ¬8+i.val<8 := by omega
  have h16 : 8+i.val<16 := by omega
  have h24 : 8+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_mapB_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 1=.scalar (.bits 64 p.mapB) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 1
  obtain ⟨bits,rfl⟩:=unsigned_parameter_shape .w64 value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.mapB := by
    apply integerBytes_injective 8
    intro i
    have hb : integerBytes 8 bits i=initial ⟨3,8+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_mapB p initial a b pre i)
  norm_num [Fin.val_ofNat,IntegerWidth.bits] at ho
  subst bits
  exact ho

#print axioms pre_parameter_mapB
#print axioms parameter_mapB_of_enabled_witness

theorem pre_parameter_output (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,16+i.val⟩=integerBytes 8 p.c i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨16+i.val,by omega⟩
  have h8 : ¬16+i.val<8 := by omega
  have h16 : ¬16+i.val<16 := by omega
  have h24 : 16+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_output_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 2=.scalar (.bits 64 p.c) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 2
  obtain ⟨bits,rfl⟩:=unsigned_parameter_shape .w64 value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.c := by
    apply integerBytes_injective 8
    intro i
    have hb : integerBytes 8 bits i=initial ⟨3,16+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_output p initial a b pre i)
  norm_num [Fin.val_ofNat,IntegerWidth.bits] at ho
  subst bits
  exact ho

#print axioms pre_parameter_output
#print axioms parameter_output_of_enabled_witness

theorem pre_parameter_tripCount (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,24+i.val⟩=integerBytes 4 p.slices i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨24+i.val,by omega⟩
  have h8 : ¬24+i.val<8 := by omega
  have h16 : ¬24+i.val<16 := by omega
  have h24 : ¬24+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_tripCount_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 3=.scalar (.bits 32 p.slices) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 3
  obtain ⟨bits,rfl⟩:=unsigned_parameter_shape .w32 value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.slices := by
    apply integerBytes_injective 4
    intro i
    have hb : integerBytes 4 bits i=initial ⟨3,24+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_tripCount p initial a b pre i)
  norm_num [Fin.val_ofNat,IntegerWidth.bits] at ho
  subst bits
  exact ho

#print axioms pre_parameter_tripCount
#print axioms parameter_tripCount_of_enabled_witness


/-- Expected launch arguments, used only as the conclusion of recovery. -/
def expectedParameterValue (p : Params) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.mapA | 1=>.bits 64 p.mapB | 2=>.bits 64 p.c | _=>.bits 32 p.slices

theorem parameter_oracle_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    e.execution.oracle thread slot.val=.scalar (expectedParameterValue p slot) := by
  fin_cases slot
  · exact parameter_mapA_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_mapB_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_output_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_tripCount_of_enabled_witness p profile initial a b pre e admission complete w laws thread

#print axioms parameter_oracle_of_enabled_witness
end HopperMatmul
