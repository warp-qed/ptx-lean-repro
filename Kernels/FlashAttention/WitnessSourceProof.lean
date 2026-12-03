
import Kernels.FlashAttention.WitnessWriteProof
namespace FlashAttention.Witness
open PTX.Model

theorem read_source_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (read : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.reads id byte value) :
    (value=initial byte ∧ byte.allocation≠3) ∨
      ∃ write,((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes write byte value := by
  rcases observed_read_partition p profile initial q k v alpha pre rf co sc id byte value read with
    ⟨outside,initialValue⟩ |⟨site,hs,eventAt,rfl,rfl⟩
  · exact Or.inl ⟨initialValue,outside⟩
  · obtain ⟨⟨buffer,delta⟩,pairMember,rfl⟩:=List.mem_map.mp hs
    cases buffer with
    | q=>left;simp [resultMemory,observationSite,allocation]
    | k=>left;simp [resultMemory,observationSite,allocation]
    | v=>left;simp [resultMemory,observationSite,allocation]
    | o=>
      right
      obtain ⟨write,value,actualWrite⟩:=output_byte_written p profile initial q k v alpha pre rf co sc delta
      have result:=write_result p profile initial q k v alpha pre rf co sc write ⟨3,delta.val⟩ value actualWrite
      refine ⟨write,?_⟩
      change ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes write
        ⟨3,delta.val⟩ (resultMemory p initial q k v alpha ⟨3,delta.val⟩)
      rw [←result]
      exact actualWrite

#print axioms read_source_value
section WitnessRelations
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
local notation "observation" => observed p profile initial q k v alpha pre
local notation "baseGraph" => ObservedExecution.toGraph (observed p profile initial q k v alpha pre) (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)

noncomputable def selectedSource (byte : PhysicalByte) : WriteSource := by
  classical
  exact if h : ∃ id value,(baseGraph).toByteGraph.writes id byte value then .event (Classical.choose h)
  else .initial

theorem selected_source_exists (byte : PhysicalByte) :
    (baseGraph).toByteGraph.sourceExists byte (selectedSource p profile initial q k v alpha pre byte) := by
  unfold selectedSource
  split
  · rename_i h
    exact Classical.choose_spec h
  · exact ⟨initial byte,rfl⟩

theorem selected_source_of_write (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (hwrite : (baseGraph).toByteGraph.writes id byte value) :
    selectedSource p profile initial q k v alpha pre byte=.event id := by
  unfold selectedSource
  split
  · rename_i h
    obtain ⟨written,hw⟩:=Classical.choose_spec h
    have heq:=(writes_unique p profile initial q k v alpha pre _ _ _
      (Classical.choose h) id byte written value hw hwrite).1
    exact congrArg WriteSource.event heq
  · rename_i h
    exact False.elim (h ⟨id,value,hwrite⟩)

noncomputable def witnessRF (byte : PhysicalByte) (source : WriteSource) (read : Nat) : Prop :=
  source=selectedSource p profile initial q k v alpha pre byte ∧
    (baseGraph).toByteGraph.readsByte read byte
noncomputable def witnessCO (byte : PhysicalByte) (source target : WriteSource) : Prop :=
  source=.initial ∧ ∃ id value,target=.event id ∧ (baseGraph).toByteGraph.writes id byte value

local notation "graph" => ObservedExecution.toGraph (observed p profile initial q k v alpha pre) (witnessRF p profile initial q k v alpha pre)
  (witnessCO p profile initial q k v alpha pre) (fun _ _=>False)

theorem witness_read_source_law (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ReadSourceLaw po cause := by
  intro read byte hr _
  refine ⟨selectedSource p profile initial q k v alpha pre byte,
    selected_source_exists p profile initial q k v alpha pre byte,⟨rfl,hr⟩,?_⟩
  intro other hother
  exact hother.1

theorem witness_value_agreement (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph).toByteGraph.ValueAgreement po cause := by
  intro read byte source value hread _ hrf
  have hs : source=selectedSource p profile initial q k v alpha pre byte:=hrf.1
  rw [hs]
  cases hselected : selectedSource p profile initial q k v alpha pre byte with
  | initial=>
    rcases read_source_value p profile initial q k v alpha pre _ _ _ read byte value hread with
      ⟨hvalue,hallocation⟩ | ⟨write,hwrite⟩
    · exact hvalue.symm
    · have he:=selected_source_of_write p profile initial q k v alpha pre write byte value hwrite
      rw [hselected] at he
      cases he
  | event write=>
    have hexists:=selected_source_exists p profile initial q k v alpha pre byte
    rw [hselected] at hexists
    obtain ⟨written,hwrite⟩:=hexists
    rcases read_source_value p profile initial q k v alpha pre _ _ _ read byte value hread with
      ⟨hvalue,hallocation⟩ | ⟨other,hother⟩
    · obtain ⟨thread,hr,hc,j,he,hbyte,hv⟩:=graph_write_cases p profile initial q k v alpha pre _ _ _
        write byte written hwrite
      have hb : byte.allocation=3:=congrArg PhysicalByte.allocation hbyte
      exact False.elim (hallocation hb)
    · have hvalue:=(writes_unique p profile initial q k v alpha pre _ _ _
        write other byte written value hwrite hother).2
      rw [←hvalue]
      exact hwrite

theorem witness_rf_endpoints : (graph).rfEndpoints := by
  intro byte source read hrf
  refine ⟨hrf.2,?_⟩
  rw [hrf.1]
  exact selected_source_exists p profile initial q k v alpha pre byte

theorem witness_co_endpoints : (graph).coEndpoints := by
  rintro byte source target ⟨rfl,id,value,rfl,hw⟩
  exact ⟨⟨initial byte,rfl⟩,⟨value,hw⟩⟩

theorem witness_coherence_structure : (graph).toByteGraph.CoherenceStructure := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro byte source ⟨rfl,id,value,he,hw⟩
    cases he
  · rintro byte source middle target ⟨rfl,id,value,rfl,hw⟩ hnext
    cases hnext.1
  · exact witness_co_endpoints p profile initial q k v alpha pre
  · intro byte write value hw
    exact ⟨rfl,write,value,rfl,hw⟩

#print axioms selected_source_exists
#print axioms selected_source_of_write
#print axioms witness_read_source_law
#print axioms witness_value_agreement
#print axioms witness_rf_endpoints
#print axioms witness_co_endpoints
#print axioms witness_coherence_structure
end WitnessRelations


end FlashAttention.Witness
