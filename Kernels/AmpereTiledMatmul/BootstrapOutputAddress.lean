import Kernels.AmpereTiledMatmul.BootstrapLoopExit
import Kernels.AmpereTiledMatmul.OutputAddressProof
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem entry_output_registers (cta : Fin 2) (lane : Fin 32) :
    OutputAddressRegisters params (thread cta lane) params.n (inputs cta).c (entry cta lane) := by
  have tile:=tile_address_registers params (thread cta lane) params.m params.n
    (inputs cta).k (start cta lane) (all_tiles_active cta lane)
  have n:=entry_parameters cta lane 4
  have c:=entry_parameters cta lane 2
  refine ⟨?_,?_,?_,n,c⟩
  · simpa [entry,sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      MachineState.write,MachineState.advance,PTX.put] using tile.2.2.2.1
  · simpa [entry,sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      MachineState.write,MachineState.advance,PTX.put] using tile.1
  · simpa [entry,sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      MachineState.write,MachineState.advance,PTX.put] using tile.2.1

theorem first_guard_register_frame (s : MachineState) (k : Word) (r : Register) (nonzero : r≠0) :
    (afterFirstLoopGuard s k).registers r=s.registers r := by
  cases active : firstLoopInactive k <;>
    simp [afterFirstLoopGuard,afterFirstLoopCompare,active,MachineState.write,
      MachineState.advance,PTX.put,nonzero]

theorem guarded_output_registers (cta : Fin 2) (lane : Fin 32) :
    OutputAddressRegisters params (thread cta lane) params.n (inputs cta).c (guarded cta lane) := by
  have regs:=entry_output_registers cta lane
  exact ⟨(first_guard_register_frame (entry cta lane) (inputs cta).k 7 (by decide)).trans regs.lane,
    (first_guard_register_frame (entry cta lane) (inputs cta).k 31 (by decide)).trans regs.row,
    (first_guard_register_frame (entry cta lane) (inputs cta).k 32 (by decide)).trans regs.column,
    (first_guard_register_frame (entry cta lane) (inputs cta).k 2 (by decide)).trans regs.columns,
    (first_guard_register_frame (entry cta lane) (inputs cta).k 27 (by decide)).trans regs.destination⟩

def outputInputRegister (slot : Fin 5) : Register :=
  match slot.val with | 0=>7 | 1=>31 | 2=>32 | 3=>2 | _=>27

theorem output_entry_register_frame (lane : Fin 32) (slot : Fin 5) :
    (outputEntry lane).registers (outputInputRegister slot)=
      (guarded 1 lane).registers (outputInputRegister slot) := by
  let r:=outputInputRegister slot
  have low : r≤32 := by fin_cases slot <;> decide
  have g:=loop_guard_register_frame (cycleEnd lane) 16 (inputs 1).k r
    (by fin_cases slot <;> decide)
  have tail:=tail_register_frame params (thread 1 lane) (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0 r
    (by fin_cases slot <;> decide) (by fin_cases slot <;> decide) (by fin_cases slot <;> decide)
  have mma:=MachineState.MmaData.next_register_frame mmaData (loadedB lane)
    (geometry params) (thread 1 lane) mmaInstruction r (by
      intro i
      rw [mma_destination_index]
      dsimp only [Register] at *
      omega)
  have b:=MachineState.LdMatrixData.next_register_frame (dataB lane) (loadedA lane)
    (geometry params) (thread 1 lane) r (by
      intro i
      have lower:=(load_b_destinations i).1
      dsimp only [Register] at *
      omega)
  have a:=MachineState.LdMatrixData.next_register_frame (dataA lane) (published lane)
    (geometry params) (thread 1 lane) r (by
      intro i
      have lower:=(load_a_destinations i).1
      dsimp only [Register] at *
      omega)
  have pub : (published lane).registers r=(guarded 1 lane).registers r := by
    simp only [published,copyPublished,copyWaited,copyCommitted,afterCopyB,afterCopyA,
      MachineState.emitKinds,MachineState.advance]
  exact g.trans (tail.trans (mma.trans (b.trans (a.trans pub))))

theorem actual_output_registers (lane : Fin 32) :
    OutputAddressRegisters params (thread 1 lane) params.n (inputs 1).c (outputEntry lane) := by
  have regs:=guarded_output_registers 1 lane
  exact ⟨(output_entry_register_frame lane 0).trans regs.lane,
    (output_entry_register_frame lane 1).trans regs.row,
    (output_entry_register_frame lane 2).trans regs.column,
    (output_entry_register_frame lane 3).trans regs.columns,
    (output_entry_register_frame lane 4).trans regs.destination⟩

noncomputable def beforeStores (cta : Fin 2) (lane : Fin 32) : MachineState :=
  if cta.val=0 then
    outputAddressPrefix params (thread cta lane) params.n (inputs cta).c (guarded cta lane) 14
  else outputAddressPrefix params (thread cta lane) params.n (inputs cta).c (outputEntry lane) 14

theorem actual_before_stores_zero (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 0 lane) (oracle 0 tail) 91=beforeStores 0 lane :=
  actual_output_addresses params profile (thread 0 lane) (oracle 0 tail) 77 params.n (inputs 0).c
    (guarded 0 lane) (guarded_output_registers 0 lane) (actual_guarded profile 0 lane tail)
    (guarded_control 0 lane).1 (guarded_control 0 lane).2.1 14 (by decide)

theorem actual_before_stores_one (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (mmaOracle lane tail) 106=beforeStores 1 lane :=
  actual_output_addresses params profile (thread 1 lane) (mmaOracle lane tail) 92 params.n (inputs 1).c
    (outputEntry lane) (actual_output_registers lane) (actual_output_entry profile lane tail)
    (output_entry_control lane).1 (output_entry_control lane).2.1 14 (by decide)

#print axioms entry_output_registers
#print axioms first_guard_register_frame
#print axioms guarded_output_registers
#print axioms output_entry_register_frame
#print axioms actual_output_registers
#print axioms actual_before_stores_zero
#print axioms actual_before_stores_one
end AmpereTiledMatmul.ParameterDependencyForward
