import Kernels.AmpereTiledMatmul.BootstrapMma
import Kernels.AmpereTiledMatmul.LoopGuardProof
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def activeSourceA (lane : Fin 32) : BitVec 64 :=
  aCopySource params (thread 1 lane) (inputs 1).n (inputs 1).k (inputs 1).a
def activeSourceB (lane : Fin 32) : BitVec 64 :=
  bCopySource params (thread 1 lane) (inputs 1).n (inputs 1).k (inputs 1).b

theorem published_parameters (lane : Fin 32) (slot : ParameterSlot) :
    (published lane).registers (slotDst slot)=some ((inputs 1).value slot) := by
  simpa only [published,copyPublished,copyWaited,copyCommitted,afterCopyB,afterCopyA,
    MachineState.emitKinds,MachineState.advance] using guarded_parameters 1 lane slot

theorem published_loop_registers (lane : Fin 32) :
    LoopRegisters params (thread 1 lane) (inputs 1) (activeSourceA lane) (activeSourceB lane)
      0 (fun _=>0) (published lane) :=
  LoopRegisters.initial params (thread 1 lane) (inputs 1) (published lane)
    (published_registers lane) (published_parameters lane)

theorem loaded_loop_registers (lane : Fin 32) :
    LoopRegisters params (thread 1 lane) (inputs 1) (activeSourceA lane) (activeSourceB lane)
      0 (fun _=>0) (loadedB lane) := by
  have a:=LoopRegisters.after_ldMatrix params (thread 1 lane) (inputs 1)
    (activeSourceA lane) (activeSourceB lane) 0 (fun _=>0) (published lane)
    (published_loop_registers lane) loadAInstruction (dataA lane) load_a_destinations
  exact LoopRegisters.after_ldMatrix params (thread 1 lane) (inputs 1)
    (activeSourceA lane) (activeSourceB lane) 0 (fun _=>0) (loadedA lane)
    a loadBInstruction (dataB lane) load_b_destinations

noncomputable def multiplied (lane : Fin 32) : MachineState :=
  mmaData.next (loadedB lane) (geometry params) (thread 1 lane) mmaInstruction

theorem concrete_mma_frame (s : MachineState) (lane : Fin 32) :
    (mmaData.next s (geometry params) (thread 1 lane) mmaInstruction).pc=s.pc+1 ∧
    (mmaData.next s (geometry params) (thread 1 lane) mmaInstruction).status=s.status ∧
    (mmaData.next s (geometry params) (thread 1 lane) mmaInstruction).query=s.query+4 ∧
    (mmaData.next s (geometry params) (thread 1 lane) mmaInstruction).instruction=s.instruction+1 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem multiplied_control (lane : Fin 32) :
    (multiplied lane).pc=85 ∧ (multiplied lane).status=.running ∧
    (multiplied lane).query=32 ∧ (multiplied lane).instruction=86 := by
  have h:=loaded_b_control lane
  have f:=concrete_mma_frame (loadedB lane) lane
  exact ⟨f.1.trans (congrArg (fun n : Nat=>n+1) h.1),f.2.1.trans h.2.1,
    f.2.2.1.trans (congrArg (fun n : Nat=>n+4) h.2.2.1),
    f.2.2.2.trans (congrArg (fun n : Nat=>n+1) h.2.2.2)⟩

theorem multiplied_registers (lane : Fin 32) :
    LoopRegisters params (thread 1 lane) (inputs 1) (activeSourceA lane) (activeSourceB lane)
      0 (fun _=>0) (multiplied lane) :=
  LoopRegisters.after_mma params (thread 1 lane) (inputs 1)
    (activeSourceA lane) (activeSourceB lane) 0 (fun _=>0) (loadedB lane)
    (loaded_loop_registers lane) mmaData

noncomputable def cycleEnd (lane : Fin 32) : MachineState :=
  tailPrefix params (thread 1 lane) (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0 4

theorem actual_cycle_end (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (mmaOracle lane tail) 90=cycleEnd lane :=
  actual_loop_tail params profile (thread 1 lane) (mmaOracle lane tail) 85 (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0 (actual_mma profile lane tail)
    (multiplied_control lane).1 (multiplied_control lane).2.1
    (multiplied_registers lane).aSource (multiplied_registers lane).bSource
    (multiplied_registers lane).counter

theorem cycle_end_control (lane : Fin 32) :
    (cycleEnd lane).pc=75 ∧ (cycleEnd lane).status=.running ∧
    (cycleEnd lane).query=32 ∧ (cycleEnd lane).instruction=91 := by
  have f:=tail_prefix_control params (thread 1 lane) (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0 4 (by decide)
  have pc:=(tail_result_registers params (thread 1 lane) (multiplied lane)
    (activeSourceA lane) (activeSourceB lane) 0).1
  have h:=multiplied_control lane
  exact ⟨pc,f.1.trans h.2.1,f.2.2.1.trans h.2.2.1,
    f.2.1.trans (congrArg (fun n : Nat=>n+1+4) h.2.2.2)⟩

theorem cycle_end_registers (lane : Fin 32) :
    LoopRegisters params (thread 1 lane) (inputs 1)
      (activeSourceA lane+32) (activeSourceB lane+32) 16 (fun _=>0) (cycleEnd lane) :=
  LoopRegisters.after_tail params (thread 1 lane) (inputs 1)
    (activeSourceA lane) (activeSourceB lane) 0 (fun _=>0) (multiplied lane)
    (multiplied_registers lane)

noncomputable def outputEntry (lane : Fin 32) : MachineState :=
  loopGuarded (cycleEnd lane) 16 (inputs 1).k

theorem actual_output_entry (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (mmaOracle lane tail) 92=outputEntry lane :=
  loop_guard_at_visit params profile (thread 1 lane) (mmaOracle lane tail) 90 (inputs 1)
    (activeSourceA lane+32) (activeSourceB lane+32) 16 (fun _=>0)
    (cycleEnd lane) (cycle_end_registers lane) (actual_cycle_end profile lane tail)
    (cycle_end_control lane).1 (cycle_end_control lane).2.1

theorem output_entry_control (lane : Fin 32) :
    (outputEntry lane).pc=90 ∧ (outputEntry lane).status=.running ∧
    (outputEntry lane).query=32 ∧ (outputEntry lane).instruction=93 := by
  have f:=loop_guard_control (cycleEnd lane) 16 (inputs 1).k
  have h:=cycle_end_control lane
  have inactive : loopInactive 16 (inputs 1).k=true := rfl
  exact ⟨by simp only [outputEntry,loopGuarded,inactive,ite_true],
    f.1.trans h.2.1,f.2.1.trans h.2.2.1,
    f.2.2.1.trans (congrArg (fun n : Nat=>n+2) h.2.2.2)⟩

#print axioms published_parameters
#print axioms published_loop_registers
#print axioms loaded_loop_registers
#print axioms concrete_mma_frame
#print axioms multiplied_control
#print axioms multiplied_registers
#print axioms actual_cycle_end
#print axioms cycle_end_control
#print axioms cycle_end_registers
#print axioms actual_output_entry
#print axioms output_entry_control
end AmpereTiledMatmul.ParameterDependencyForward
