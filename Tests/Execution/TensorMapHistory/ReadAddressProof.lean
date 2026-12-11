import Tests.Execution.TensorMapHistory.ReadInventoryProof
import Common.Proof.Composition.SequentialMemoryRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem parameter_address_preserved (profile : MachineProfile) (first second : BitVec 64)
    (grid : Fin 2) (slot : Fin 2) (i : Fin 8) :
    memoryPlan.layout (history profile first second) grid.val (memory grid.val).layout
      ((parameterAccess grid.val slot).footprint.byteAt i)=some ⟨3+2*grid.val,8*slot.val+i.val⟩ := by
  have localAddress : (memory grid.val).layout ((parameterAccess grid.val slot).footprint.byteAt i)=
      some ⟨3+2*grid.val,8*slot.val+i.val⟩:=by
    fin_cases grid <;> fin_cases slot <;> fin_cases i <;> rfl
  unfold SequentialMemoryPlan.layout
  rw [localAddress]
  apply private_resolution profile first second
  fin_cases grid <;> simp

theorem source_address_preserved (profile : MachineProfile) (first second : BitVec 64)
    (slot : Fin 2) (word : BitVec 64) (i : Fin 8) :
    memoryPlan.layout (history profile first second) 1 (memory 1).layout
      ((sourceAccess slot word).footprint.byteAt i)=some ⟨2,8*slot.val+i.val⟩ := by
  have localAddress : (memory 1).layout ((sourceAccess slot word).footprint.byteAt i)=
      some ⟨2,8*slot.val+i.val⟩:=by fin_cases slot <;> fin_cases i <;> rfl
  unfold SequentialMemoryPlan.layout
  rw [localAddress]
  exact persistent_resolution profile first second 1 ⟨2,8*slot.val+i.val⟩ (by change 2<3;decide)

theorem parameter_physical_iff (profile : MachineProfile) (first second : BitVec 64)
    (grid : Fin 2) (slot : Fin 2) (byte : PhysicalByte) (value : SymbolicByte) :
    (parameterAccess grid.val slot).atPhysical
      (memoryPlan.layout (history profile first second) grid.val (memory grid.val).layout) byte value ↔
      ∃ i : Fin 8,byte=⟨3+2*grid.val,8*slot.val+i.val⟩ ∧ value=integerBytes 8 (parameterPointer slot) i := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i,located,payload⟩
    have actual:=parameter_address_preserved profile first second grid slot i
    have equal:=actual.symm.trans located
    exact ⟨i,(Option.some.inj equal).symm,payload.symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,parameter_address_preserved profile first second grid slot i,rfl⟩

theorem source_physical_iff (profile : MachineProfile) (first second : BitVec 64)
    (slot : Fin 2) (word : BitVec 64) (byte : PhysicalByte) (value : SymbolicByte) :
    (sourceAccess slot word).atPhysical
      (memoryPlan.layout (history profile first second) 1 (memory 1).layout) byte value ↔
      ∃ i : Fin 8,byte=⟨2,8*slot.val+i.val⟩ ∧ value=integerBytes 8 word i := by
  rw [MemoryAccess.atPhysical_iff_index]
  constructor
  · rintro ⟨i,located,payload⟩
    have actual:=source_address_preserved profile first second slot word i
    have equal:=actual.symm.trans located
    exact ⟨i,(Option.some.inj equal).symm,payload.symm⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,source_address_preserved profile first second slot word i,rfl⟩

theorem parameter_W0 (profile : MachineProfile) (first second : BitVec 64)
    (grid : Fin 2) (slot : Fin 2) (i : Fin 8) :
    memoryPlan.initialImage (history profile first second) ⟨3+2*grid.val,8*slot.val+i.val⟩=
      integerBytes 8 (parameterPointer slot) i := by
  fin_cases grid
  · let stage:=producerStage profile
    let snapshot : SequentialSnapshot:=⟨stage.launch (inputImage first second),producerObserved profile first second⟩
    let byte : PhysicalByte:=⟨3,8*slot.val+i.val⟩
    have entry : stage.entryParameterByte byte:=by
      refine ⟨BitVec.ofNat 64 (8*slot.val+i.val),?_⟩
      fin_cases slot <;> fin_cases i <;> rfl
    have origin:=memoryPlan.initialByte_launch (history profile first second) 3
      ⟨0,some 1,.launch 0 3⟩ 0 3 (8*slot.val+i.val)
      (by rfl) rfl rfl (by rfl) snapshot (by unfold history;rfl)
    have initialized:=memoryPlan.initialImage_of_resolved_origin (history profile first second)
      byte (snapshot.kernel.initial byte) origin
    have parameter:=stage.input_parameter (inputImage first second) byte entry
    change memoryPlan.initialImage (history profile first second) byte=_
    rw [initialized]
    change (stage.launch (inputImage first second)).initial byte=_
    rw [parameter]
    fin_cases slot <;> fin_cases i <;>
      simp [stage,byte,producerStage,privateImage,parameterPointer]
  · let stage:=consumerStage profile
    let snapshot : SequentialSnapshot:=⟨stage.launch ((producerObserved profile first second).observe),consumerObserved profile first second⟩
    let byte : PhysicalByte:=⟨5,8*slot.val+i.val⟩
    have entry : stage.entryParameterByte byte:=by
      refine ⟨BitVec.ofNat 64 (8*slot.val+i.val),?_⟩
      fin_cases slot <;> fin_cases i <;> rfl
    have origin:=memoryPlan.initialByte_launch (history profile first second) 5
      ⟨1,some 2,.launch 1 5⟩ 1 5 (8*slot.val+i.val)
      (by rfl) rfl rfl (by rfl) snapshot (by unfold history;rfl)
    have initialized:=memoryPlan.initialImage_of_resolved_origin (history profile first second)
      byte (snapshot.kernel.initial byte) origin
    have parameter:=stage.input_parameter ((producerObserved profile first second).observe) byte entry
    change memoryPlan.initialImage (history profile first second) byte=_
    rw [initialized]
    change (stage.launch ((producerObserved profile first second).observe)).initial byte=_
    rw [parameter]
    fin_cases slot <;> fin_cases i <;>
      simp [stage,byte,consumerStage,privateImage,parameterPointer]

theorem tensor_W0 (profile : MachineProfile) (first second : BitVec 64)
    (slot : Fin 2) (i : Fin 8) :
    memoryPlan.initialImage (history profile first second) ⟨2,8*slot.val+i.val⟩=
      integerBytes 8 (if slot.val=0 then first else second) i := by
  rw [persistent_W0 profile first second _ (by change 2<3;decide)]
  fin_cases slot <;> fin_cases i <;> rfl

#print axioms parameter_W0
#print axioms tensor_W0
end PTX.Model.Tests.TensorMapHistory
