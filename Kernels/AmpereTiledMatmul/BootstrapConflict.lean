import Kernels.AmpereTiledMatmul.BootstrapGraphSequence
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def mixedReadOperation : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry params).threadId (thread 1 0)),.load,⟨.weak,none,.generic⟩,
    some (copyReadA 0),none⟩
noncomputable def mixedWriteOperation : MemoryOperation SymbolicByte :=
  ⟨.gpuThread ((geometry params).threadId (thread 0 0)),.store,⟨.weak,none,.generic⟩,
    none,some (outputStoreAccess 0 0 0)⟩

theorem actual_mixed_read_endpoint (profile : MachineProfile) :
    (graph profile).memory? 393=some mixedReadOperation := by
  change (graph profile).events[393]?.bind Event.memory?=_
  rw [graph_events]
  rfl

theorem actual_mixed_write_endpoint (profile : MachineProfile) :
    (graph profile).memory? 8=some mixedWriteOperation := by
  change (graph profile).events[8]?.bind Event.memory?=_
  rw [graph_events]
  rfl

theorem actual_mixed_read_byte (profile : MachineProfile) :
    (graph profile).toByteGraph.reads 393 ⟨0,512⟩ (.bits 0) := by
  refine ⟨mixedReadOperation,actual_mixed_read_endpoint profile,copyReadA 0,rfl,
    (copyReadA 0).footprint.byteAt ⟨0,by decide⟩,?_,?_⟩
  · exact (copyReadA 0).atAddress_byteAt ⟨0,by decide⟩
  · rfl

theorem actual_mixed_write_byte (profile : MachineProfile) :
    (graph profile).toByteGraph.writes 8 ⟨0,512⟩ (realBytes .f32 0 ⟨0,by decide⟩) := by
  refine ⟨mixedWriteOperation,actual_mixed_write_endpoint profile,outputStoreAccess 0 0 0,rfl,
    (outputStoreAccess 0 0 0).footprint.byteAt ⟨0,by decide⟩,?_,?_⟩
  · exact (outputStoreAccess 0 0 0).atAddress_byteAt ⟨0,by decide⟩
  · rfl

theorem actual_mixed_virtual_overlap (profile : MachineProfile) :
    (graph profile).toByteGraph.virtualOverlap 393 8 := by
  refine ⟨mixedReadOperation,mixedWriteOperation,copyReadA 0,outputStoreAccess 0 0 0,
    actual_mixed_read_endpoint profile,actual_mixed_write_endpoint profile,
    Or.inl rfl,Or.inr rfl,⟨⟨.global 0,4608⟩,?_,?_⟩⟩ <;> decide

theorem actual_mixed_not_strong (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.strong (graph profile).po 393 8 := by
  rintro ⟨a,b,ha,hb,strong⟩
  have hea : a=mixedReadOperation :=
    Option.some.inj (ha.symm.trans (actual_mixed_read_endpoint profile))
  have heb : b=mixedWriteOperation :=
    Option.some.inj (hb.symm.trans (actual_mixed_write_endpoint profile))
  subst a;subst b
  have h:=strong.2.2 (copyReadA 0) (outputStoreAccess 0 0 0) (Or.inl rfl) (Or.inr rfl)
  have bad : (16:Nat)=4 := h.2.2
  cases bad

theorem actual_mixed_nonuniform (profile : MachineProfile) :
    ¬(graph profile).toByteGraph.uniformSize 393 8 := by
  intro h
  have bad : (16:Nat)=4 :=
    (h mixedReadOperation mixedWriteOperation (copyReadA 0) (outputStoreAccess 0 0 0)
      (actual_mixed_read_endpoint profile) (actual_mixed_write_endpoint profile)
      (Or.inl rfl) (Or.inr rfl)).2.2
  cases bad

/-- Both actual endpoints, allocation and conflict are already derived from
the real source. Unorderedness under the final witness remains an obligation. -/
theorem actual_race_of_unordered (profile : MachineProfile) (cause : PhysicalByte → Rel Nat)
    (forward : ¬cause ⟨0,512⟩ 393 8) (backward : ¬cause ⟨0,512⟩ 8 393) :
    (graph profile).toByteGraph.dataRace (graph profile).po cause 393 8 :=
  ⟨⟨0,512⟩,⟨by decide,actual_mixed_virtual_overlap profile,
      Or.inr ⟨⟨.bits 0,actual_mixed_read_byte profile⟩,
        ⟨realBytes .f32 0 ⟨0,by decide⟩,actual_mixed_write_byte profile⟩⟩⟩,
    forward,backward,actual_mixed_not_strong profile⟩

#print axioms actual_mixed_read_endpoint
#print axioms actual_mixed_write_endpoint
#print axioms actual_mixed_read_byte
#print axioms actual_mixed_write_byte
#print axioms actual_mixed_virtual_overlap
#print axioms actual_mixed_not_strong
#print axioms actual_mixed_nonuniform
#print axioms actual_race_of_unordered
end AmpereTiledMatmul.ParameterDependencyForward
