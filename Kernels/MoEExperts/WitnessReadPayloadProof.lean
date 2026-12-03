import Kernels.MoEExperts.WitnessStoreProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_unwritten_if_not_output (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (byte : PhysicalByte) (notE0 : byte.allocation≠7) (notE1 : byte.allocation≠8)
    (write : Nat) (value : SymbolicByte) :
    ¬((witnessObserved p profile initial routes inputs weights pre).toGraph rf co sc).toByteGraph.writes write byte value:=by
  intro written
  rcases witness_writes_only_output p profile initial routes inputs weights pre rf co sc write byte value written with h|h
  · exact notE0 h
  · exact notE1 h

theorem witness_read_payload (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial routes inputs weights pre)).toByteGraph.reads read byte value) :
    (value=initial byte ∧ ∀ write written,
      ¬(IndependentWriterWitness.baseGraph (witnessObserved p profile initial routes inputs weights pre)).toByteGraph.writes write byte written) ∨
    ∃ write,(IndependentWriterWitness.baseGraph (witnessObserved p profile initial routes inputs weights pre)).toByteGraph.writes write byte value:=by
  rcases byte with ⟨alloc,offset⟩
  rcases witness_read_cases p profile initial routes inputs weights pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read ⟨alloc,offset⟩ value h with
    ⟨notE0,notE1,payload⟩|⟨site,member,event,physical,payload⟩
  · exact Or.inl ⟨payload,witness_unwritten_if_not_output p profile initial routes inputs weights pre
      _ _ _ ⟨alloc,offset⟩ notE0 notE1⟩
  · by_cases output : alloc=7 ∨ alloc=8
    · have bound : offset<4*(p.arena.n.toNat*p.arena.h.toNat):=by
        have siteBound:=observation_output_bound p site member (by rw [←physical];exact output)
        simpa only [←physical] using siteBound
      rcases output with h7|h8
      · subst alloc
        obtain ⟨write,written⟩:=witness_output_offset_written p profile initial routes inputs weights pre
          (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) 0 ⟨offset,bound⟩
        exact Or.inr ⟨write,by rw [payload];exact written⟩
      · subst alloc
        obtain ⟨write,written⟩:=witness_output_offset_written p profile initial routes inputs weights pre
          (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) 1 ⟨offset,bound⟩
        exact Or.inr ⟨write,by rw [payload];exact written⟩
    · have notE0 : alloc≠7:=by intro same;exact output (Or.inl same)
      have notE1 : alloc≠8:=by intro same;exact output (Or.inr same)
      exact Or.inl ⟨payload.trans (resultMemory_unchanged p initial routes inputs weights ⟨alloc,offset⟩ notE0 notE1),
        witness_unwritten_if_not_output p profile initial routes inputs weights pre _ _ _ ⟨alloc,offset⟩ notE0 notE1⟩

theorem witness_write_before_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (write read : Nat) (byte : PhysicalByte) (written value : SymbolicByte)
    (hw : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial routes inputs weights pre)).toByteGraph.writes write byte written)
    (hr : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial routes inputs weights pre)).toByteGraph.reads read byte value) :
    write<read:=by
  obtain ⟨thread,rowBound,colBound,j,event,physical,payload⟩:=witness_write_cases p profile initial routes inputs weights pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written hw
  have output:=witness_writes_only_output p profile initial routes inputs weights pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte written hw
  obtain ⟨site,member,observer⟩:=witness_read_is_observer p profile initial routes inputs weights pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read byte value hr output
  have before:=witness_program_position p profile initial routes inputs weights pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write _ event
    ⟨(geometry p).threadId thread,canonicalOutputClock p routes thread pre.expertGrids rowBound,0,0⟩ rfl
  have after:=witness_observer_position p profile initial routes inputs weights pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) read _ observer
    (geometry p).launch site.address rfl
  omega

#print axioms witness_unwritten_if_not_output
#print axioms witness_read_payload
#print axioms witness_write_before_read
end MoEExperts
