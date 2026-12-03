import Kernels.MoERouting.WitnessMemoryProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem witness_read_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (value=initial byte ∧ byte.allocation≠2) ∨
      ∃ write,((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).toByteGraph.writes write byte value := by
  obtain ⟨op,hm,access,hr,hphysical⟩:=h
  change ((witnessObserved p profile initial score0 score1 pre).toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical (memory p).layout byte value at hphysical
  rcases witness_memory_cases p profile initial score0 score1 pre rf co sc id op hm with
    ⟨thread,slot,rfl⟩ | ⟨thread,hi,rfl⟩ | ⟨thread,hi,rfl⟩ | ⟨thread,hi,rfl⟩ | ⟨site,hs,rfl⟩
  · cases hr
    have hb:=witness_parameter_read_initial p initial score0 score1 pre slot byte value hphysical
    exact Or.inl ⟨hb.2,by rw [hb.1];decide⟩
  · cases hr
    obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial score0 score1 pre .score0
      ⟨index p thread,hi⟩ (realBytes .f32 (score0 ⟨index p thread,hi⟩)) byte value hphysical
    left
    rw [hbyte,hvalue]
    exact ⟨(pre.input0 ⟨index p thread,hi⟩ j).symm,by change 0≠2;decide⟩
  · cases hr
    obtain ⟨j,hbyte,hvalue⟩:=buffer_access_physical p initial score0 score1 pre .score1
      ⟨index p thread,hi⟩ (realBytes .f32 (score1 ⟨index p thread,hi⟩)) byte value hphysical
    left
    rw [hbyte,hvalue]
    exact ⟨(pre.input1 ⟨index p thread,hi⟩ j).symm,by change 1≠2;decide⟩
  · cases hr
  · cases hr
    have hb:=observer_access_physical_unique (memory p).layout site
      (resultMemory p initial score0 score1 site.physical) byte value
      ((observationDomain p initial score0 score1 pre).resolved site hs) hphysical
    rcases hb with ⟨rfl,rfl⟩
    obtain ⟨buffer,_,inside⟩:=List.mem_flatMap.mp hs
    obtain ⟨delta,_,rfl⟩:=List.mem_map.mp inside
    by_cases route : buffer=2
    · subst buffer
      right
      have hd : delta.val<4*p.n.toNat := delta.isLt
      let i : Fin p.n.toNat:=⟨delta.val/4,by omega⟩
      let j : Fin 4:=⟨delta.val%4,by omega⟩
      obtain ⟨write,hw⟩:=witness_output_byte_written p profile initial score0 score1 pre rf co sc i j
      have hoff : 4*i.val+j.val=delta.val := by
        dsimp [i,j]
        simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div delta.val 4
      have hvalue : resultMemory p initial score0 score1 (p.arena.site 2 delta).physical=
          integerBytes 4 (routeWord (score0 i) (score1 i)) j := by
        simp [resultMemory,MoEPipeline.Arena.site,MoEPipeline.allocation,hd,i,j]
      refine ⟨write,?_⟩
      rw [hvalue]
      simpa [MoEPipeline.Arena.site,MoEPipeline.allocation,hoff] using hw
    · have notOutput : MoEPipeline.allocation buffer≠2 := by
        intro same
        apply route
        apply MoEPipeline.allocation_injective
        simpa [MoEPipeline.allocation] using same
      left
      simp [resultMemory,MoEPipeline.Arena.site,notOutput]


theorem witness_read_payload (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.reads id byte value) :
    (value=initial byte ∧ ∀ write written,
      ¬(IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.writes write byte written) ∨
    ∃ write,(IndependentWriterWitness.baseGraph (witnessObserved p profile initial score0 score1 pre)).toByteGraph.writes write byte value := by
  rcases witness_read_source_value p profile initial score0 score1 pre
    (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) id byte value h with ⟨hv,notOutput⟩ | written
  · left
    refine ⟨hv,?_⟩
    intro write value hw
    obtain ⟨thread,hi,j,event,eq,_⟩:=witness_write_cases p profile initial score0 score1 pre
      (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False) write byte value hw
    exact notOutput (congrArg PhysicalByte.allocation eq)
  · exact Or.inr written

#print axioms witness_read_source_value
#print axioms witness_read_payload
end MoERouting
