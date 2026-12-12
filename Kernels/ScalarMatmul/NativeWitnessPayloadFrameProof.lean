import Kernels.ScalarMatmul.NativeWitnessOutputFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

section Payload
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial a b pre larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial a b pre larger domain) rf co sc
include extension

theorem witness_outside_output_unwritten (byte : PhysicalByte)
    (outside : ¬(byte.allocation=2 ∧ byte.offset<4*(p.m.toNat*p.n.toNat))) (id : Nat) (value : SymbolicByte) :
    ¬(g).toByteGraph.writes id byte value := by
  intro writing
  obtain ⟨thread,hr,hc,j,event,byteEq,valueEq⟩ :=
    witness_write_cases p profile initial a b pre larger extension domain rf co sc id byte value writing
  apply outside
  rw [byteEq]
  exact ⟨rfl,by
    change 4*(outputCell p thread hr hc).val+j.val<4*(p.m.toNat*p.n.toNat)
    have hi : (outputCell p thread hr hc).val<p.m.toNat*p.n.toNat := (outputCell p thread hr hc).isLt
    have hj := j.isLt
    omega⟩

/-- Every actual added Observer read is accounted for, including parameter
aliases, untouched extra allocations and tails beyond the output matrix. -/
theorem witness_read_payload (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (g).toByteGraph.reads id byte value) :
    (value=initial byte ∧ ∀ write written,¬(g).toByteGraph.writes write byte written) ∨
      ∃ write,(g).toByteGraph.writes write byte value := by
  rcases witness_read_partition p profile initial a b pre larger extension domain rf co sc id byte value reading with
    ⟨notOutput,unchanged⟩ | ⟨site,member,event,rfl,rfl⟩
  · exact Or.inl ⟨unchanged,witness_outside_output_unwritten p profile initial a b pre larger extension domain
      rf co sc byte (fun output => notOutput output.1)⟩
  · by_cases output : site.physical.allocation=2 ∧ site.physical.offset<4*(p.m.toNat*p.n.toNat)
    · obtain ⟨write,writing⟩ := witness_output_byte_written p profile initial a b pre larger extension domain
        rf co sc ⟨site.physical.offset,output.2⟩
      have physical : site.physical=⟨2,site.physical.offset⟩ := by
        calc
          site.physical=(⟨site.physical.allocation,site.physical.offset⟩ : PhysicalByte) := rfl
          _=(⟨2,site.physical.offset⟩ : PhysicalByte) := by rw [output.1]
      exact Or.inr ⟨write,Eq.mpr
        (congrArg (fun physical => (g).toByteGraph.writes write physical
          (resultMemory p initial a b physical)) physical) writing⟩
    · have unchanged : resultMemory p initial a b site.physical=initial site.physical := by
        unfold resultMemory
        by_cases allocation : site.physical.allocation=2
        · rw [if_pos allocation,dif_neg (show ¬site.physical.offset<4*(p.m.toNat*p.n.toNat) from fun bound => output ⟨allocation,bound⟩)]
        · rw [if_neg allocation]
      exact Or.inl ⟨unchanged,witness_outside_output_unwritten p profile initial a b pre larger extension domain rf co sc site.physical output⟩
end Payload
#print axioms witness_read_payload

end
end ScalarMatmul.NativeFrame
