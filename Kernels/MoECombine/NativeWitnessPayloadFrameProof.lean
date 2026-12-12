import Kernels.MoECombine.NativeWitnessOutputFrameProof

namespace MoECombine.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

section Payload
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (domain : GlobalObservationDomain larger.layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
local notation "fixture" => witnessObserved p profile initial first second pre larger domain
local notation "g" => ObservedExecution.toGraph (witnessObserved p profile initial first second pre larger domain) rf co sc
include extension

theorem witness_outside_output_unwritten (byte : PhysicalByte)
    (outside : ¬(byte.allocation=9 ∧ byte.offset<4*elements p)) (id : Nat) (value : SymbolicByte) :
    ¬(g).toByteGraph.writes id byte value := by
  intro writing
  obtain ⟨thread,hr,hc,j,event,byteEq,payload⟩:=
    witness_write_cases p profile initial first second pre larger extension domain rf co sc id byte value writing
  apply outside
  rw [byteEq]
  have inside:=matrix_cell_lt hr hc
  change row p thread*p.arena.h.toNat+col p thread<elements p at inside
  exact ⟨rfl,by have small:=j.isLt;change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val<4*elements p;omega⟩

/-- Check every actual read in this same enlarged graph. Extra global
views, parameter aliases and unwritten output tails are all retained. -/
theorem witness_read_payload (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (g).toByteGraph.reads id byte value) :
    (value=initial byte ∧ ∀ write written,¬(g).toByteGraph.writes write byte written) ∨
      ∃ write,(g).toByteGraph.writes write byte value := by
  obtain ⟨op,found,access,selected,physical⟩:=reading
  change (g).memory? id=some op at found
  change access.atPhysical larger.layout byte value at physical
  rcases witness_memory_cases p profile initial first second pre larger extension domain rf co sc id op found with
    ⟨thread,slot,rfl⟩ | ⟨thread,hr,hc,buffer,rfl,event⟩ | ⟨site,member,rfl,event⟩
  · cases selected
    let arg:=parameterArguments p slot
    have original:=(extension.memoryAccess_physical_iff ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) arg.encoded arg.encoded.size _
      (parameter_access_valid p thread slot arg.encoded arg.size) byte value).mpr physical
    have correct:=MoECombine.witness_parameter_read_initial p initial first second pre slot byte value original
    exact Or.inl ⟨correct.2,witness_outside_output_unwritten p profile initial first second pre larger extension domain rf co sc byte
      (by rw [correct.1];simp)⟩
  · fin_cases buffer
    · cases selected
      obtain ⟨j,byteEq,payload⟩:=buffer_physical p initial first second pre larger extension 0
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) byte value physical
      refine Or.inl ⟨?_,witness_outside_output_unwritten p profile initial first second pre larger extension domain rf co sc byte ?_⟩
      · rw [byteEq,payload];exact (pre.first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j).symm
      · rw [byteEq];simp [allocation]
    · cases selected
      obtain ⟨j,byteEq,payload⟩:=buffer_physical p initial first second pre larger extension 1
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
        (realBytes .f32 (second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) byte value physical
      refine Or.inl ⟨?_,witness_outside_output_unwritten p profile initial first second pre larger extension domain rf co sc byte ?_⟩
      · rw [byteEq,payload];exact (pre.second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j).symm
      · rw [byteEq];simp [allocation]
    · cases selected
  · cases selected
    have resolved:=observer_access_physical_unique larger.layout site
      (resultMemory p initial first second site.physical) byte value (domain.resolved site member) physical
    rcases resolved with ⟨rfl,rfl⟩
    by_cases output : site.physical.allocation=9 ∧ site.physical.offset<4*elements p
    · have physical : site.physical=⟨9,site.physical.offset⟩:=
        congrArg (fun allocation=>({allocation:=allocation,offset:=site.physical.offset} : PhysicalByte)) output.1
      obtain ⟨write,writing⟩:=witness_output_offset_written p profile initial first second pre larger extension domain rf co sc
        ⟨site.physical.offset,output.2⟩
      exact Or.inr ⟨write,by rw [physical];exact writing⟩
    · have unchanged : resultMemory p initial first second site.physical=initial site.physical:=by
        by_cases allocation : site.physical.allocation=9
        · have outside : ¬site.physical.offset<4*elements p:=fun bound=>output ⟨allocation,bound⟩
          simp only [resultMemory,allocation,outside,reduceIte]
        · simp only [resultMemory,allocation,reduceIte]
      exact Or.inl ⟨unchanged,witness_outside_output_unwritten p profile initial first second pre larger extension domain rf co sc site.physical output⟩
end Payload

#print axioms witness_outside_output_unwritten
#print axioms witness_read_payload
end
end MoECombine.NativeFrame
