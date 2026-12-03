import Kernels.AmpereTiledMatmul.BootstrapLoadA
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

noncomputable def loadedA (lane : Fin 32) : MachineState :=
  (dataA lane).next (published lane) (geometry params) (thread 1 lane)

theorem loaded_a_control (lane : Fin 32) :
    (loadedA lane).pc=83 ∧ (loadedA lane).status=.running ∧
    (loadedA lane).query=21 ∧ (loadedA lane).instruction=84 := by
  have h:=published_control lane
  have f:=load_a_control params (thread 1 lane) (dataA lane) (published lane)
  exact ⟨f.1.trans (congrArg (fun n : Nat=>n+1) h.1),f.2.2.1.trans h.2.1,
    f.2.2.2.trans (congrArg (fun n : Nat=>n+13) h.2.2.1),
    f.2.1.trans (congrArg (fun n : Nat=>n+1) h.2.2.2)⟩

theorem load_a_keeps_register (s : MachineState)
    (d : MachineState.LdMatrixData loadAInstruction) (r : Register)
    (h43 : r≠43) (h44 : r≠44) (h45 : r≠45) (h46 : r≠46)
    (t : ThreadCoord (geometry params)) :
    (d.next s (geometry params) t).registers r=s.registers r := by
  change
    ((((s.write 43 (.packedReal .f16 2 (d.values ⟨0,by decide⟩))).write 44
      (.packedReal .f16 2 (d.values ⟨1,by decide⟩))).write 45
      (.packedReal .f16 2 (d.values ⟨2,by decide⟩))).write 46
      (.packedReal .f16 2 (d.values ⟨3,by decide⟩))).registers r = _
  simp [MachineState.write,PTX.put,h43,h44,h45,h46,Ne.symm h43,Ne.symm h44,
    Ne.symm h45,Ne.symm h46]

noncomputable def dataB (lane : Fin 32) : MachineState.LdMatrixData loadBInstruction :=
  ⟨rowB lane,some ⟨.shared ((geometry params).threadId (thread 1 lane)).cta,rowB lane⟩,
    EventOrder.identity 4,fun _ _=>0,matrixAccessB lane⟩

theorem b_raw_pointer (lane : Fin 32) :
    (loadedA lane).memoryPointer (geometry params) (thread 1 lane) loadBInstruction.address
      =.ok (rowB lane) := by
  have regs:=published_registers lane
  have keep:=load_a_keeps_register (published lane) (dataA lane) 16
    (by decide) (by decide) (by decide) (by decide) (thread 1 lane)
  have rowReg : (loadedA lane).registers 16=some (.bits 32 (sharedBRow params (thread 1 lane))) :=
    keep.trans regs.bRow
  have ptr : (loadedA lane).memoryPointer (geometry params) (thread 1 lane) loadBInstruction.address
      =.ok ((sharedBRow params (thread 1 lane)).setWidth 64) := by
    simp [loadBInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,rowReg,pure,Except.pure,bind,Except.bind]
  exact ptr.trans (congrArg Except.ok (concrete_rows lane).2.1)

theorem b_address_oracle (lane : Fin 32) (tail : Oracle) (i : Fin 4) :
    MachineState.readOracle (matrixOracle lane tail) (21+1+2+i.val)=
      .ok (.bits 64 (rowB (selectB lane i).addressLane)) := by
  fin_cases i <;> rfl

theorem data_b_access (lane : Fin 32) (tail : Oracle) (i : Fin 4) :
    MachineState.ldMatrixDataAccess (loadedA lane) (geometry params) (thread 1 lane)
      (memory params) (matrixOracle lane tail) loadBInstruction (dataB lane).values i=
      .ok ((dataB lane).accesses i) := by
  have query := (loaded_a_control lane).2.2.1
  have laneEq := (concrete_rows lane).2.2
  have oracleValue:=b_address_oracle lane tail i
  unfold MachineState.ldMatrixDataAccess
  simp only [loadBInstruction,LdMatrixCount.registers,query,laneEq]
  rw [oracleValue]
  change (do
    let access ← MachineState.makeMemoryAccess (memory params)
      ((geometry params).threadId (thread 1 lane)) .sharedCTA (matrixPointerB lane i) halfZero 2
    if access.footprint.space != MemorySpace.shared ((geometry params).threadId (thread 1 lane)).cta then
      throw (MachineFault.memory "ldmatrix data must belong to the executing CTA")
    return access)=.ok (matrixAccessB lane i)
  rw [valid_matrix_access_b]
  simp only [bind,Except.bind,matrixAccessB,bne_self_eq_false,Bool.false_eq_true,
    ite_false,pure,Except.pure]

theorem data_b_valid (lane : Fin 32) (tail : Oracle) :
    (dataB lane).Valid (loadedA lane)
      ((dataB lane).next (loadedA lane) (geometry params) (thread 1 lane))
      (geometry params) (thread 1 lane) (memory params) (matrixOracle lane tail) := by
  constructor
  · rfl
  · exact Or.inr rfl
  · decide
  · exact b_raw_pointer lane
  · fin_cases lane <;> decide
  · intro supplier
    have ls : lane.val<16 := by simpa only [(concrete_rows lane).2.2,loadBInstruction,LdMatrixCount.registers] using supplier
    exact ⟨⟨.shared ((geometry params).threadId (thread 1 lane)).cta,rowB lane⟩,
      rfl,rfl,row_b_header lane ls,row_b_header lane ls⟩
  · rw [(loaded_a_control lane).2.2.1]
    rfl
  · intro i
    rw [(loaded_a_control lane).2.2.1]
    fin_cases i <;> rfl
  · exact data_b_access lane tail
  · rfl

theorem actual_matrix_b (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (matrixOracle lane tail) 84=
      (dataB lane).next (loadedA lane) (geometry params) (thread 1 lane) := by
  exact MachineState.run_step_of_eval program (geometry params) (thread 1 lane) profile
    (memory params) (matrixOracle lane tail) 83 (loadedA lane) _ (.ldMatrix loadBInstruction)
    (actual_matrix_a profile lane tail) (loaded_a_control lane).2.1
    (by rw [(loaded_a_control lane).1];exact load_b_source_fetch)
    (MachineState.evalLdMatrix_of_data _ _ _ _ _ _ _ _ (data_b_valid lane tail))

#print axioms loaded_a_control
#print axioms load_a_keeps_register
#print axioms b_raw_pointer
#print axioms b_address_oracle
#print axioms data_b_access
#print axioms data_b_valid
#print axioms actual_matrix_b
end AmpereTiledMatmul.ParameterDependencyForward
