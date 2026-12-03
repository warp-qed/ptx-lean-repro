import Kernels.AmpereTiledMatmul.BootstrapMatrixAccess
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

noncomputable def matrixTail (lane : Fin 32) (tail : Oracle) : Oracle := fun q=>
  if q=8 then .permutation 8 (EventOrder.identity 8)
  else if 9≤q ∧ q<13 then .scalar (.packedReal .f16 2 (fun _=>0))
  else if h : 13≤q ∧ q<21 then
    .scalar (.bits 64 (rowA (selectA lane ⟨q-13,by omega⟩).addressLane))
  else if q=21 then .permutation 4 (EventOrder.identity 4)
  else if 22≤q ∧ q<24 then .scalar (.packedReal .f16 2 (fun _=>0))
  else if h : 24≤q ∧ q<28 then
    .scalar (.bits 64 (rowB (selectB lane ⟨q-24,by omega⟩).addressLane))
  else tail q

noncomputable def matrixOracle (lane : Fin 32) (tail : Oracle) : Oracle :=
  oracle 1 (copyTail (matrixTail lane tail))

noncomputable def dataA (lane : Fin 32) : MachineState.LdMatrixData loadAInstruction :=
  ⟨rowA lane,some ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,rowA lane⟩,
    EventOrder.identity 8,fun _ _=>0,matrixAccessA lane⟩

theorem a_raw_pointer (lane : Fin 32) :
    (published lane).memoryPointer (geometry params) (thread 1 lane) loadAInstruction.address
      =.ok (rowA lane) := by
  have regs:=published_registers lane
  have ptr : (published lane).memoryPointer (geometry params) (thread 1 lane) loadAInstruction.address
      =.ok ((sharedARow params (thread 1 lane)).setWidth 64) := by
    simp [loadAInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,regs.aRow,pure,Except.pure,bind,Except.bind]
  exact ptr.trans (congrArg Except.ok (concrete_rows lane).1)

theorem a_address_oracle (lane : Fin 32) (tail : Oracle) (i : Fin 8) :
    MachineState.readOracle (matrixOracle lane tail) (8+1+4+i.val)=
      .ok (.bits 64 (rowA (selectA lane i).addressLane)) := by
  fin_cases i <;> rfl

theorem data_a_access (lane : Fin 32) (tail : Oracle) (i : Fin 8) :
    MachineState.ldMatrixDataAccess (published lane) (geometry params) (thread 1 lane)
      (memory params) (matrixOracle lane tail) loadAInstruction (dataA lane).values i=
      .ok ((dataA lane).accesses i) := by
  have query := (published_control lane).2.2.1
  have laneEq := (concrete_rows lane).2.2
  have oracleValue:=a_address_oracle lane tail i
  unfold MachineState.ldMatrixDataAccess
  simp only [loadAInstruction,LdMatrixCount.registers,query,laneEq]
  rw [oracleValue]
  change (do
    let access ← MachineState.makeMemoryAccess (memory params)
      ((geometry params).threadId (thread 1 lane)) .sharedCTA (matrixPointerA lane i) halfZero 2
    if access.footprint.space != MemorySpace.shared ((geometry params).threadId (thread 1 lane)).cta then
      throw (MachineFault.memory "ldmatrix data must belong to the executing CTA")
    return access)=.ok (matrixAccessA lane i)
  rw [valid_matrix_access_a]
  simp only [bind,Except.bind,matrixAccessA,bne_self_eq_false,Bool.false_eq_true,
    ite_false,pure,Except.pure]

theorem data_a_valid (lane : Fin 32) (tail : Oracle) :
    (dataA lane).Valid (published lane)
      ((dataA lane).next (published lane) (geometry params) (thread 1 lane))
      (geometry params) (thread 1 lane) (memory params) (matrixOracle lane tail) := by
  constructor
  · rfl
  · exact Or.inr rfl
  · decide
  · exact a_raw_pointer lane
  · fin_cases lane <;> decide
  · intro _
    exact ⟨⟨.shared ((geometry params).threadId (thread 1 lane)).cta,rowA lane⟩,
      rfl,rfl,row_a_header lane,row_a_header lane⟩
  · rw [(published_control lane).2.2.1]
    rfl
  · intro i
    rw [(published_control lane).2.2.1]
    fin_cases i <;> rfl
  · exact data_a_access lane tail
  · rfl

theorem actual_matrix_a (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (matrixOracle lane tail) 83=
      (dataA lane).next (published lane) (geometry params) (thread 1 lane) := by
  exact MachineState.run_step_of_eval program (geometry params) (thread 1 lane) profile
    (memory params) (matrixOracle lane tail) 82 (published lane) _ (.ldMatrix loadAInstruction)
    (actual_publication profile lane (matrixTail lane tail)) (published_control lane).2.1
    (by rw [(published_control lane).1];exact load_a_source_fetch)
    (MachineState.evalLdMatrix_of_data _ _ _ _ _ _ _ _ (data_a_valid lane tail))

#print axioms a_raw_pointer
#print axioms a_address_oracle
#print axioms data_a_access
#print axioms data_a_valid
#print axioms actual_matrix_a
end AmpereTiledMatmul.ParameterDependencyForward
