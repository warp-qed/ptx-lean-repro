import Kernels.AmpereTiledMatmul.InputWriteExclusionProof
import Common.Proof.Execution.Trace.RunClockRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Projection of actual events. Generation numbers are deliberately absent;
they remain chosen by the same graph's barrier matching witness. -/
def arrivalRecords (events : List (Event SymbolicByte)) : List (ProgramPoint × BarrierUse) :=
  events.filterMap Event.barrierArrival?

theorem arrival_records_append (first last : List (Event SymbolicByte)) :
    arrivalRecords (first++last)=arrivalRecords first++arrivalRecords last := by
  simp [arrivalRecords,List.filterMap_append]

theorem arrival_records_cp_async (issuer : ThreadId) (instruction : Nat)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) :
    arrivalRecords (cpAsyncEvents issuer instruction read write)=[] := by
  cases read <;> rfl

theorem arrival_records_publication (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    arrivalRecords (copyPublished p thread s).events=arrivalRecords s.events++
      [(⟨(geometry p).threadId thread,s.instruction+2,0,0⟩,⟨0,none,true⟩)] := by
  rw [publication_actual_events]
  simp [arrivalRecords,List.filterMap_append,List.filterMap_cons,Event.barrierArrival?]

theorem arrival_records_ldmatrix (p : Params) (thread : ThreadCoord (geometry p))
    (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec) (s : MachineState) :
    arrivalRecords (d.next s (geometry p) thread).events=arrivalRecords s.events := by
  rw [d.emitted_events]
  simp [arrivalRecords,List.filterMap_append,List.filterMap_map,Event.barrierArrival?]

theorem arrival_records_mma (p : Params) (thread : ThreadCoord (geometry p))
    (spec : Mma16816Instruction) (d : MachineState.MmaData) (s : MachineState) :
    arrivalRecords (d.next s (geometry p) thread spec).events=arrivalRecords s.events := by
  rw [d.emitted_event]
  simp [arrivalRecords,List.filterMap_append,Event.barrierArrival?]

theorem arrival_records_tail (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) :
    arrivalRecords (tailPrefix p thread s a b counter 4).events=arrivalRecords s.events++
      [(⟨(geometry p).threadId thread,s.instruction,0,0⟩,⟨0,none,true⟩)] := by
  simp [arrivalRecords,tailPrefix,tailBarrier,MachineState.emitKinds,MachineState.advance,
    MachineState.write,Event.barrierArrival?,List.filterMap_append]

theorem arrival_records_two_copies (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (readA readB : Option (MemoryAccess SymbolicByte))
    (writeA writeB : MemoryAccess SymbolicByte)
    (events : next.events=s.events++
      cpAsyncEvents ((geometry p).threadId thread) s.instruction readA writeA++
      cpAsyncEvents ((geometry p).threadId thread) (s.instruction+1) readB writeB) :
    arrivalRecords next.events=arrivalRecords s.events := by
  rw [events,arrival_records_append,arrival_records_append,
    arrival_records_cp_async,arrival_records_cp_async,List.append_nil,List.append_nil]

/-- Exact two actual arrival records per active iteration. Addresses, values,
and generation labels remain those of the original unified execution. -/
theorem actual_iteration_arrival_records (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    arrivalRecords (runState p profile thread (e.execution.oracle thread) (index+15)).events=
      arrivalRecords s.events++
        [(⟨(geometry p).threadId thread,s.instruction+6,0,0⟩,⟨0,none,true⟩),
         (⟨(geometry p).threadId thread,s.instruction+10,0,0⟩,⟨0,none,true⟩)] := by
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
  rw [runTail,arrival_records_tail]
  have guardRecords : arrivalRecords guarded.events=arrivalRecords s.events:=by
    rw [guardFrame.2.2.2.1]
  have copyRecords:=arrival_records_two_copies p thread guarded copyB readA readB writeA writeB copyEvents
  have firstRecords : arrivalRecords loadA.events=arrivalRecords published.events:=by
    rw [validA.nextState]
    exact arrival_records_ldmatrix p thread loadAInstruction dA published
  have secondRecords : arrivalRecords loadB.events=arrivalRecords loadA.events:=by
    rw [validB.nextState]
    exact arrival_records_ldmatrix p thread loadBInstruction dB loadA
  have matrixRecords : arrivalRecords product.events=arrivalRecords loadB.events:=by
    rw [validMma.2.2.2.2.2.2]
    exact arrival_records_mma p thread mmaInstruction d loadB
  have loadAClock : loadA.instruction=published.instruction+1:=by
    rw [validA.nextState]
    exact (load_a_control p thread dA published).2.1
  have loadBClock : loadB.instruction=loadA.instruction+1:=by
    rw [validB.nextState]
    exact (load_b_control p thread dB loadA).2.1
  have productClock : product.instruction=loadB.instruction+1:=by
    rw [validMma.2.2.2.2.2.2]
    rfl
  have publishClock : copyB.instruction+2=s.instruction+6:=by
    rw [copyInstruction,guardFrame.2.2.1] <;> omega
  have tailClock : product.instruction=s.instruction+10:=by
    rw [productClock,loadBClock,loadAClock,publishFrame.2.1,copyInstruction,guardFrame.2.2.1] <;> omega
  rw [matrixRecords,secondRecords,firstRecords,arrival_records_publication,copyRecords,guardRecords,
    publishClock,tailClock]
  simp only [List.append_assoc,List.singleton_append,List.nil_append]

#print axioms arrival_records_publication
#print axioms arrival_records_ldmatrix
#print axioms arrival_records_tail
#print axioms actual_iteration_arrival_records
end AmpereTiledMatmul.Verification
