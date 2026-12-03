import Kernels.AmpereTiledMatmul.BootstrapLoadB
import Kernels.AmpereTiledMatmul.LoopControlProof
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

noncomputable def loadedB (lane : Fin 32) : MachineState :=
  (dataB lane).next (loadedA lane) (geometry params) (thread 1 lane)

theorem loaded_b_control (lane : Fin 32) :
    (loadedB lane).pc=84 ∧ (loadedB lane).status=.running ∧
    (loadedB lane).query=28 ∧ (loadedB lane).instruction=85 := by
  have h:=loaded_a_control lane
  have f:=load_b_control params (thread 1 lane) (dataB lane) (loadedA lane)
  exact ⟨f.1.trans (congrArg (fun n : Nat=>n+1) h.1),f.2.2.1.trans h.2.1,
    f.2.2.2.trans (congrArg (fun n : Nat=>n+7) h.2.2.1),
    f.2.1.trans (congrArg (fun n : Nat=>n+1) h.2.2.2)⟩

theorem load_b_keeps_register (s : MachineState)
    (d : MachineState.LdMatrixData loadBInstruction) (r : Register)
    (h47 : r≠47) (h48 : r≠48) (t : ThreadCoord (geometry params)) :
    (d.next s (geometry params) t).registers r=s.registers r := by
  change ((s.write 47 (.packedReal .f16 2 (d.values ⟨0,by decide⟩))).write 48
    (.packedReal .f16 2 (d.values ⟨1,by decide⟩))).registers r=_
  simp [MachineState.write,PTX.put,h47,h48]

theorem loaded_a_values (lane : Fin 32) (i : Fin 4) :
    (loadedB lane).registers (loadAInstruction.destination i)=
      some (.packedReal .f16 2 (fun _=>0)) := by
  have keep:=load_b_keeps_a_registers params (thread 1 lane) (dataB lane) (loadedA lane) i
  have value:=MachineState.LdMatrixData.result_register (dataA lane) (published lane)
    (geometry params) (thread 1 lane) (by decide) i
  exact keep.trans value

theorem loaded_b_values (lane : Fin 32) (i : Fin 2) :
    (loadedB lane).registers (loadBInstruction.destination i)=
      some (.packedReal .f16 2 (fun _=>0)) :=
  MachineState.LdMatrixData.result_register (dataB lane) (loadedA lane)
    (geometry params) (thread 1 lane) (by decide) i

theorem loaded_accumulators (lane : Fin 32) (i : Fin 4) :
    (loadedB lane).registers (49+i.val)=some (.real .f32 0) := by
  have b:=load_b_keeps_register (loadedA lane) (dataB lane) (49+i.val)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (thread 1 lane)
  have a:=load_a_keeps_register (published lane) (dataA lane) (49+i.val)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) (thread 1 lane)
  exact b.trans (a.trans ((published_registers lane).accumulators i))

noncomputable def mmaTail (tail : Oracle) : Oracle := fun q=>
  if 28≤q ∧ q<32 then .scalar (.real .f32 0) else tail q

noncomputable def mmaOracle (lane : Fin 32) (tail : Oracle) : Oracle :=
  matrixOracle lane (mmaTail tail)

noncomputable def mmaData : MachineState.MmaData :=
  ⟨fun _ _=>0,fun _ _=>0,fun _=>0,fun _=>0⟩

theorem mma_data_valid (lane : Fin 32) (tail : Oracle) :
    mmaData.valid (loadedB lane)
      (mmaData.next (loadedB lane) (geometry params) (thread 1 lane) mmaInstruction)
      (geometry params) (thread 1 lane) (mmaOracle lane tail) mmaInstruction := by
  refine ⟨rfl,by decide,?_,?_,?_,?_,rfl⟩
  · intro i
    change ((loadedB lane).operand (geometry params) (thread 1 lane)
      (.register (loadAInstruction.destination i)) >>= MachineState.packedHalf .f16 2)=.ok _
    simp [MachineState.operand,loaded_a_values lane i,MachineState.packedHalf,packedHalfView,FloatFormat.isHalf,
      bind,Except.bind,mmaData]
  · intro i
    change ((loadedB lane).operand (geometry params) (thread 1 lane)
      (.register (loadBInstruction.destination i)) >>= MachineState.packedHalf .f16 2)=.ok _
    simp [MachineState.operand,loaded_b_values lane i,MachineState.packedHalf,packedHalfView,FloatFormat.isHalf,
      bind,Except.bind,mmaData]
  · intro i
    have value:=loaded_accumulators lane i
    rw [←mma_destination_index] at value
    change ((loadedB lane).operand (geometry params) (thread 1 lane)
      (.register (mmaInstruction.destination i)) >>= MachineState.real .f32)=.ok _
    simp [MachineState.operand,MachineState.real,value,bind,Except.bind,mmaData]
  · intro i
    rw [(loaded_b_control lane).2.2.1]
    fin_cases i <;> rfl

theorem actual_mma (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (mmaOracle lane tail) 85=
      mmaData.next (loadedB lane) (geometry params) (thread 1 lane) mmaInstruction := by
  exact MachineState.run_step_of_eval program (geometry params) (thread 1 lane) profile
    (memory params) (mmaOracle lane tail) 84 (loadedB lane) _ (.mma16816 mmaInstruction)
    (actual_matrix_b profile lane (mmaTail tail)) (loaded_b_control lane).2.1
    (by rw [(loaded_b_control lane).1];exact mma_source_fetch)
    (MachineState.evalMma16816_of_data _ _ _ _ _ _ _ (mma_data_valid lane tail))

#print axioms loaded_b_control
#print axioms load_b_keeps_register
#print axioms loaded_a_values
#print axioms loaded_b_values
#print axioms loaded_accumulators
#print axioms mma_data_valid
#print axioms actual_mma
end AmpereTiledMatmul.ParameterDependencyForward
