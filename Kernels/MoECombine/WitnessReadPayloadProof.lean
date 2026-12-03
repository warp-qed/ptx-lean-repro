import Kernels.MoECombine.WitnessStoreProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem observation_output_bound (p : Params) (site : GlobalObservationSite)
    (member : site∈observationSites p) (output : site.physical.allocation=9) :
    site.physical.offset<4*elements p := by
  obtain ⟨buffer,_,inside⟩:=List.mem_flatMap.mp member
  obtain ⟨delta,_,rfl⟩:=List.mem_map.mp inside
  have same : buffer=8:=by
    fin_cases buffer <;> simp [MoEPipeline.Arena.site,MoEPipeline.allocation] at output ⊢
  subst buffer
  simpa [MoEPipeline.Arena.site,MoEPipeline.Arena.byteLength,elements,Nat.mul_assoc] using delta.isLt

theorem witness_read_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (value=initial byte ∧ byte.allocation≠9) ∨
      ∃ write,((witnessObserved p profile initial first second pre).toGraph rf co sc).toByteGraph.writes write byte value := by
  obtain ⟨op,hm,access,hr,physical⟩:=h
  rcases witness_memory_cases p profile initial first second pre rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,rowBound,colBound,buffer,rfl,event⟩ | ⟨site,member,rfl,event⟩
  · cases hr
    have parameters:=witness_parameter_read_initial p initial first second pre slot byte value physical
    exact Or.inl ⟨parameters.2,by rw [parameters.1];decide⟩
  · fin_cases buffer
    · cases hr
      obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial first second pre 0
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt rowBound colBound⟩
        (realBytes .f32 (first ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩)) byte value physical
      left
      rw [byteEq,valueEq]
      exact ⟨(pre.first ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩ j).symm,by change 7≠9;decide⟩
    · cases hr
      obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial first second pre 1
        ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt rowBound colBound⟩
        (realBytes .f32 (second ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩)) byte value physical
      left
      rw [byteEq,valueEq]
      exact ⟨(pre.second ⟨row p thread,rowBound⟩ ⟨col p thread,colBound⟩ j).symm,by change 8≠9;decide⟩
    · cases hr
  · cases hr
    have unique:=observer_access_physical_unique (memory p).layout site
      (resultMemory p initial first second site.physical) byte value
      ((observationDomain p initial first second pre).resolved site member) physical
    rcases unique with ⟨rfl,rfl⟩
    by_cases output : site.physical.allocation=9
    · right
      have bound:=observation_output_bound p site member output
      obtain ⟨write,written⟩:=witness_output_offset_written p profile initial first second pre rf co sc
        ⟨site.physical.offset,bound⟩
      have same : site.physical=⟨9,site.physical.offset⟩:=
        congrArg (fun allocation=>({allocation:=allocation,offset:=site.physical.offset} : PhysicalByte)) output
      exact ⟨write,by rw [←same] at written;exact written⟩
    · left
      exact ⟨by simp [resultMemory,output],output⟩

theorem witness_read_payload (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial first second pre)).toByteGraph.reads id byte value) :
    (value=initial byte ∧ ∀ write written,
      ¬(IndependentWriterWitness.baseGraph (witnessObserved p profile initial first second pre)).toByteGraph.writes write byte written) ∨
    ∃ write,(IndependentWriterWitness.baseGraph (witnessObserved p profile initial first second pre)).toByteGraph.writes write byte value := by
  rcases witness_read_source_value p profile initial first second pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id byte value h with ⟨hv,notOutput⟩ | written
  · left
    refine ⟨hv,?_⟩
    intro write value hw
    obtain ⟨thread,hr,hc,j,event,eq,_⟩:=witness_write_cases p profile initial first second pre
      (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte value hw
    exact notOutput (congrArg PhysicalByte.allocation eq)
  · exact Or.inr written

#print axioms observation_output_bound
#print axioms witness_read_source_value
#print axioms witness_read_payload
end MoECombine
