import Kernels.MoERouting.NativeWitnessOutputFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

section Payload
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial score0 score1 pre larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial score0 score1 pre larger domain) rf co sc
include extension

theorem witness_outside_output_unwritten (byte : PhysicalByte)
    (outside : ¬ (byte.allocation=2 ∧ byte.offset<4*p.n.toNat)) (id : Nat) (value : SymbolicByte) :
    ¬ (g).toByteGraph.writes id byte value := by
  intro writing
  obtain ⟨thread,inside,j,event,byteEq,valueEq⟩ :=
    witness_write_cases p profile initial score0 score1 pre larger extension domain rf co sc id byte value writing
  apply outside
  rw [byteEq]
  exact ⟨rfl,by change 4*index p thread+j.val<4*p.n.toNat;have bound:=j.isLt;omega⟩

/-- EVERY actual reader's bytes are checked, including newly allocated
Observer sites, aliases of input/parameter storage, and unwritten Y tails. -/
theorem witness_read_payload (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (g).toByteGraph.reads id byte value) :
    (value=initial byte ∧ ∀ write written,¬(g).toByteGraph.writes write byte written) ∨
      ∃ write,(g).toByteGraph.writes write byte value := by
  obtain ⟨operation,found,accessed,selected,physical⟩ := reading
  change (g).memory? id=some operation at found
  change accessed.atPhysical larger.layout byte value at physical
  rcases witness_memory_cases p profile initial score0 score1 pre larger extension domain rf co sc id operation found with
    ⟨thread,slot,rfl⟩ | ⟨thread,inside,rfl⟩ | ⟨thread,inside,rfl⟩ | ⟨thread,inside,rfl⟩ | ⟨site,member,rfl⟩
  · cases selected
    let arg := parameterArguments p slot
    have original := (extension.memoryAccess_physical_iff ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) arg.encoded arg.encoded.size _
      (parameter_access_valid p thread slot arg.encoded arg.size) byte value).mpr physical
    have correct := MoERouting.witness_parameter_read_initial p initial score0 score1 pre slot byte value original
    exact Or.inl ⟨correct.2,witness_outside_output_unwritten p profile initial score0 score1 pre larger extension domain rf co sc byte
      (by rw [correct.1];simp)⟩
  · cases selected
    obtain ⟨j,byteEq,valueEq⟩ := buffer_physical p initial score0 score1 pre larger extension .score0
      ⟨index p thread,inside⟩ (realBytes .f32 (score0 ⟨index p thread,inside⟩)) byte value physical
    refine Or.inl ⟨?_,witness_outside_output_unwritten p profile initial score0 score1 pre larger extension domain rf co sc byte ?_⟩
    · rw [byteEq,valueEq]
      exact (pre.input0 ⟨index p thread,inside⟩ j).symm
    · rw [byteEq]
      simp [allocation]
  · cases selected
    obtain ⟨j,byteEq,valueEq⟩ := buffer_physical p initial score0 score1 pre larger extension .score1
      ⟨index p thread,inside⟩ (realBytes .f32 (score1 ⟨index p thread,inside⟩)) byte value physical
    refine Or.inl ⟨?_,witness_outside_output_unwritten p profile initial score0 score1 pre larger extension domain rf co sc byte ?_⟩
    · rw [byteEq,valueEq]
      exact (pre.input1 ⟨index p thread,inside⟩ j).symm
    · rw [byteEq]
      simp [allocation]
  · cases selected
  · cases selected
    have resolved := observer_access_physical_unique larger.layout site
      (resultMemory p initial score0 score1 site.physical) byte value (domain.resolved site member) physical
    rcases resolved with ⟨rfl,rfl⟩
    by_cases output : site.physical.allocation=2 ∧ site.physical.offset<4*p.n.toNat
    · let i : Fin p.n.toNat := ⟨site.physical.offset/4,by omega⟩
      let j : Fin 4 := ⟨site.physical.offset%4,by omega⟩
      have position : 4*i.val+j.val=site.physical.offset := by dsimp [i,j];omega
      have byteEq : site.physical=⟨2,4*i.val+j.val⟩ := by
        calc site.physical=⟨site.physical.allocation,site.physical.offset⟩ := rfl
             _=⟨2,4*i.val+j.val⟩ := by rw [output.1,position]
      have expected : resultMemory p initial score0 score1 site.physical=
          integerBytes 4 (routeWord (score0 i) (score1 i)) j := by
        simp [resultMemory,output.1,output.2,i,j]
      obtain ⟨write,writing⟩ := witness_output_byte_written p profile initial score0 score1 pre larger extension domain rf co sc i j
      exact Or.inr ⟨write,by rw [expected,byteEq];exact writing⟩
    · have unchanged : resultMemory p initial score0 score1 site.physical=initial site.physical := by
        unfold resultMemory
        by_cases allocation : site.physical.allocation=2
        · rw [if_pos allocation,dif_neg (show ¬site.physical.offset<4*p.n.toNat from fun bound => output ⟨allocation,bound⟩)]
        · rw [if_neg allocation]
      exact Or.inl ⟨unchanged,witness_outside_output_unwritten p profile initial score0 score1 pre larger extension domain rf co sc site.physical output⟩
end Payload

#print axioms witness_read_payload
end
end MoERouting.NativeFrame
