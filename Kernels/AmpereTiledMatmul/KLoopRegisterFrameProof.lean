import Kernels.AmpereTiledMatmul.LaunchKHistoryProof
import Kernels.AmpereTiledMatmul.OutputAddressProof

namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Demand-driven frame for the lane/tile registers used by the output block.
This follows actual successful copies and matrix instructions; it does not
assume any matrix value or strengthen the consistency predicate. -/
theorem actual_iteration_low_register_frame (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false)
    (register : Register) (low : register≤32) (nonpredicate : register≠0)
    (noncounter : register≠20) :
    (runState p profile thread (e.execution.oracle thread) (index+15)).registers register=
      s.registers register := by
  let O:=e.execution.oracle thread
  have hexit : (runState p profile thread O (e.execution.steps thread)).status=.exited:=complete thread
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=loop_guard_at_visit p profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    two_actual_loop_copies p profile thread O (e.execution.steps thread) (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runState p profile thread O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=loop_publication_at_visit p profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runState p profile thread O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,_,loadBStatus,_⟩:=
    two_actual_matrix_loads p profile thread O (e.execution.steps thread) (index+7)
      hexit published runPublished publishPC publishStatus
  change runState p profile thread O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    actual_mma_at_visit p profile thread O (e.execution.steps thread) (index+9)
      hexit loadB runLoadB loadBPC84 loadBRunning
  change runState p profile thread O (index+10)=product at runProduct
  have regsA : LoopRegisters p thread inputs a b counter accumulator loadA := by
    rw [validA.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator published publishRegs
      loadAInstruction dA load_a_destinations
  have regsB : LoopRegisters p thread inputs a b counter accumulator loadB := by
    rw [validB.nextState]
    exact LoopRegisters.after_ldMatrix p thread inputs a b counter accumulator loadA regsA
      loadBInstruction dB load_b_destinations
  have regsProduct : LoopRegisters p thread inputs a b counter d.result product := by
    rw [validMma.2.2.2.2.2.2]
    exact LoopRegisters.after_mma p thread inputs a b counter accumulator loadB regsB d
  have productPC85 : product.pc=85:=by rw [productPC,loadBPC84]
  have productRunning : product.status=.running:=productStatus.trans loadBRunning
  have runTail:=actual_loop_tail p profile thread O (index+10) product a b counter
    runProduct productPC85 productRunning regsProduct.aSource regsProduct.bSource regsProduct.counter
  change runState p profile thread O (index+15)=tailPrefix p thread product a b counter 4 at runTail
  rw [runTail]
  calc
    (tailPrefix p thread product a b counter 4).registers register=product.registers register:=
      tail_register_frame p thread product a b counter register (by dsimp only [Register] at *; omega) (by dsimp only [Register] at *; omega) noncounter
    _=loadB.registers register:=by
      rw [validMma.2.2.2.2.2.2]
      apply MachineState.MmaData.next_register_frame
      intro i
      rw [mma_destination_index]
      dsimp only [Register] at *
      omega
    _=loadA.registers register:=by
      rw [validB.nextState]
      apply MachineState.LdMatrixData.next_register_frame
      intro i
      have lower:=(load_b_destinations i).1
      dsimp only [Register] at *
      omega
    _=published.registers register:=by
      rw [validA.nextState]
      apply MachineState.LdMatrixData.next_register_frame
      intro i
      have lower:=(load_a_destinations i).1
      dsimp only [Register] at *
      omega
    _=copyB.registers register:=congrArg (fun registers=>registers register) publishFrame.2.2.2.2
    _=guarded.registers register:=congrArg (fun registers=>registers register) copyRegs
    _=s.registers register:=loop_guard_register_frame s counter inputs.k register nonpredicate

/-- Lift the actual per-iteration frame over an arbitrary finite active
history, using the same witness as the accumulator history. -/
theorem actual_history_low_register_frame (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (register : Register) (low : register≤32) (nonpredicate : register≠0)
    (noncounter : register≠20) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      (runState p profile thread (e.execution.oracle thread) (index+15*count)).registers register=
        s.registers register := by
  intro count
  induction count with
  | zero=>
    intro _
    simpa only [Nat.mul_zero,Nat.add_zero] using congrArg (fun state=>state.registers register) hstart
  | succ count ih=>
    intro active
    have earlierActive : ∀ earlier,earlier<count →
        loopInactive (counterAt counter earlier) inputs.k=false:=by
      intro earlier bound
      exact active earlier (by omega)
    have previousFrame:=ih earlierActive
    obtain ⟨previous,previousAccumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
      actual_active_history p profile initial e admitted complete w constraints thread index
        inputs a b counter accumulator s hstart hpc hs regs count earlierActive
    have stepFrame:=actual_iteration_low_register_frame p profile initial e complete thread
      (index+15*count) inputs (pointerAt a count) (pointerAt b count) (counterAt counter count)
      previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious
      (active count (by omega)) register low nonpredicate noncounter
    have time : index+15*count+15=index+15*(count+1):=by omega
    rw [time] at stepFrame
    rw [←runPrevious] at stepFrame
    exact stepFrame.trans previousFrame

#print axioms actual_iteration_low_register_frame
#print axioms actual_history_low_register_frame
end AmpereTiledMatmul
