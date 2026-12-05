import Kernels.AmpereTiledMatmul.WitnessWriteRaceProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Derived byte property of this witness's entry/A/B input reads. -/
def InputByteRead (p : Params) (initial : InitialMemory) (access : MemoryAccess SymbolicByte) : Prop:=
  ∀ byte value,access.atPhysical (memory p).layout byte value →
    value=initial byte ∧ (byte.allocation=0 ∨ byte.allocation=1 ∨ byte.allocation=3)

theorem answer_bytes_initial (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (slot : ParameterSlot) (i : Fin (answers p slot).encoded.size) :
    (answers p slot).encoded.bytes i=initial ⟨3,slotOffset slot+i.val⟩ := by
  fin_cases slot
  · exact (pre_parameter_a p initial a b pre i).symm
  · exact (pre_parameter_b p initial a b pre i).symm
  · exact (pre_parameter_c p initial a b pre i).symm
  · exact (pre_parameter_m p initial a b pre i).symm
  · exact (pre_parameter_n p initial a b pre i).symm
  · exact (pre_parameter_k p initial a b pre i).symm

theorem parameter_input_byte (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (slot : ParameterSlot) :
    InputByteRead p initial (parameterAccess p slot (answers p slot).encoded (answers p slot).size) := by
  intro byte value actual
  obtain ⟨i,mapped,valueEq⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp actual
  have known:=parameter_byte_resolves p slot (answers p slot).encoded (answers p slot).size i
  have byteEq:=Option.some.inj (mapped.symm.trans known)
  subst byte
  exact ⟨valueEq.symm.trans (answer_bytes_initial p initial a b pre slot i),Or.inr (Or.inr rfl)⟩

theorem a_source_input_byte (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val) (aPayload p c slice) 16=.ok access) :
    InputByteRead p c.initial access := by
  intro byte value actual
  obtain ⟨i,byteEq,valueEq⟩:=global_access_physical_bytes p c.thread
    (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val) (aPayload p c slice) 16 0
    (fun i=>aCopyByteOffset p c.thread slice.val i) access made
    (by intro i;exact a_copy_byte_layout p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt i)
    byte value actual
  subst byte
  exact ⟨valueEq,Or.inl rfl⟩

theorem b_source_input_byte (p : Params) (c : ActiveInput p) (slice : Fin (p.k.toNat/16))
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) (bPayload p c slice) 8=.ok access) :
    InputByteRead p c.initial access := by
  intro byte value actual
  obtain ⟨i,byteEq,valueEq⟩:=global_access_physical_bytes p c.thread
    (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) (bPayload p c slice) 8 1
    (fun i=>bCopyByteOffset p c.thread slice.val i) access made
    (by intro i;exact b_copy_byte_layout p c.initial c.a c.b c.pre c.thread c.active slice.val slice.isLt i)
    byte value actual
  subst byte
  exact ⟨valueEq,Or.inr (Or.inl rfl)⟩

theorem graph_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph (observed p profile initial a b pre)).toByteGraph.writes id byte value) :
    byte.allocation=2 ∨ 4≤byte.allocation := by
  obtain ⟨thread,active,event,access,_,classified,physical⟩:=
    graph_positive_written_byte p profile initial a b pre w id byte value written
  rcases classified with ⟨slice,isB,copy⟩|⟨i,_,accessEq⟩
  · exact Or.inr (positive_copy_physical_allocation p ⟨initial,a,b,pre,thread,active⟩
      slice isB event access copy byte value physical)
  · rw [accessEq] at physical
    obtain ⟨_,byteEq,_⟩:=output_access_physical_byte p ⟨initial,a,b,pre,thread,active⟩ i byte value physical
    exact Or.inl (congrArg PhysicalByte.allocation byteEq)

theorem ranked_selected_initial_of_unwritten {launch : KernelLaunch} (p : Params)
    (e : ObservedExecution launch) (byte : PhysicalByte) (read : Nat)
    (unwritten : ∀ write value,¬(rankedGraph p e).toByteGraph.writes write byte value) :
    rankedSelectedSource p e byte read=.initial := by
  classical
  unfold rankedSelectedSource
  split
  · rename_i present
    obtain ⟨write,eligible⟩:=present
    obtain ⟨_,⟨value,actual⟩,_⟩:=(eligible_writes_spec p e byte read write).mp eligible
    exact False.elim (unwritten write value actual)
  · rfl

theorem ranked_input_read_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (access : MemoryAccess SymbolicByte) (input : InputByteRead p initial access)
    (read : Nat) (byte : PhysicalByte) (value : SymbolicByte) (source : WriteSource)
    (physical : access.atPhysical (memory p).layout byte value)
    (selected : (rankedGraph p (observed p profile initial a b pre)).rf byte source read) :
    (rankedGraph p (observed p profile initial a b pre)).toByteGraph.sourceValue byte source value := by
  let e:=observed p profile initial a b pre
  obtain ⟨valueEq,allocation⟩:=input byte value physical
  have unwritten : ∀ write written,¬(rankedGraph p e).toByteGraph.writes write byte written:=by
    intro write written actual
    have allowed:=graph_write_allocation p profile initial a b pre (rankedWitness p e) write byte written actual
    rcases allocation with zero|one|three <;> rcases allowed with two|large <;> omega
  have initialSource:=ranked_selected_initial_of_unwritten p e byte read unwritten
  rw [selected.1,initialSource]
  exact valueEq.symm

#print axioms parameter_input_byte
#print axioms a_source_input_byte
#print axioms b_source_input_byte
#print axioms ranked_input_read_value
end AmpereTiledMatmul.Witness
