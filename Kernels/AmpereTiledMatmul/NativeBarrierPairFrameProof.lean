import Kernels.AmpereTiledMatmul.NativeBarrierInventoryFrameProof
import Kernels.AmpereTiledMatmul.NativeCopyCompletionEventFrameProof
import Kernels.AmpereTiledMatmul.BarrierPairExecutionProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Both real publication/reuse arrival-return pairs are located by the
common actual-prefix rule in the SAME enlarged graph. No matching generation
is chosen or inferred from event-list position. -/
theorem observed_barrier_pair_of_prefix (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p))
    (index : Nat) (state : MachineState) (before : index≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) index=state) (instruction : Nat)
    (arrival : (⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩ : Event SymbolicByte)∈state.events)
    (returned : (⟨.program ⟨(geometry p).threadId thread,instruction,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩ : Event SymbolicByte)∈state.events) :
    ∃ arriveId returnId,
      (w.graph e).barrierArrival? arriveId=some (⟨(geometry p).threadId thread,instruction,0,0⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierReturn? returnId=some (⟨(geometry p).threadId thread,instruction,1,1⟩,⟨0,none,true⟩) := by
  obtain ⟨arriveId,arriveHere⟩:=observed_event_of_prefix e admitted thread index before state reached _ arrival
  obtain ⟨returnId,returnHere⟩:=observed_event_of_prefix e admitted thread index before state reached _ returned
  have actualArrival : (w.graph e).event? arriveId=some
      ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩:=
    arriveHere w.rf w.co w.sc
  have actualReturn : (w.graph e).event? returnId=some
      ⟨.program ⟨(geometry p).threadId thread,instruction,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩:=
    returnHere w.rf w.co w.sc
  refine ⟨arriveId,returnId,?_,?_⟩
  · simp [ExecutionGraph.barrierArrival?,actualArrival,Event.barrierArrival?]
  · simp [ExecutionGraph.barrierReturn?,actualReturn,Event.barrierReturn?]

/-- Each actual active iteration contains both actual arrival/return pairs,
in the same observed graph used by the constraint witness. -/
theorem actual_iteration_graph_barrier_pairs (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    ∃ publishArrival publishReturn reuseArrival reuseReturn,
      (w.graph e).barrierArrival? publishArrival=some (⟨(geometry p).threadId thread,s.instruction+6,0,0⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierReturn? publishReturn=some (⟨(geometry p).threadId thread,s.instruction+6,1,1⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierArrival? reuseArrival=some (⟨(geometry p).threadId thread,s.instruction+10,0,0⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierReturn? reuseReturn=some (⟨(geometry p).threadId thread,s.instruction+10,1,1⟩,⟨0,none,true⟩) := by
  let O:=e.execution.oracle thread
  have hexit : (runNative p profile thread larger O (e.execution.steps thread)).status=.exited:=complete thread
  let guarded:=loopGuarded s counter inputs.k
  have runGuard:=loop_guard_at_visit p larger profile thread O index inputs a b counter accumulator s
    regs hstart hpc hs
  have guardFrame:=loop_guard_control s counter inputs.k
  have guardPC : guarded.pc=77 := by
    rw [guardFrame.2.2.2.2 active,hpc]
  have guardStatus : guarded.status=.running:=guardFrame.1.trans hs
  have guardRegs : LoopRegisters p thread inputs a b counter accumulator guarded:=
    LoopRegisters.after_guard p thread inputs a b counter accumulator s regs
  obtain ⟨copyA,copyB,readA,readB,writeA,writeB,queryA,queryB,runCopyA,runCopyB,dataA,dataB,
    copyEvents,copyQuery,copyRegs,copyStatus,copyPC,copyInstruction⟩:=
    two_actual_loop_copies p larger extension profile thread O (e.execution.steps thread) (index+2) hexit
      inputs a b counter accumulator guarded runGuard guardPC guardStatus guardRegs
  change runNative p profile thread larger O (index+4)=copyB at runCopyB
  have copyEndPC : copyB.pc=79:=by rw [copyPC,guardPC]
  have copyEndStatus : copyB.status=.running:=copyStatus.trans guardStatus
  have copyEndRegs : LoopRegisters p thread inputs a b counter accumulator copyB:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator guarded copyB guardRegs copyRegs
  let published:=copyPublished p thread copyB
  have runPublished:=loop_publication_at_visit p larger profile thread O (index+4) copyB
    runCopyB copyEndPC copyEndStatus
  change runNative p profile thread larger O (index+7)=published at runPublished
  have publishFrame:=publication_control_frame p thread copyB
  have publishPC : published.pc=82:=by rw [publishFrame.1,copyEndPC]
  have publishStatus : published.status=.running:=publishFrame.2.2.1.trans copyEndStatus
  have publishRegs : LoopRegisters p thread inputs a b counter accumulator published:=
    LoopRegisters.of_registers_eq p thread inputs a b counter accumulator copyB published copyEndRegs
      publishFrame.2.2.2.2
  obtain ⟨loadA,loadB,dA,dB,runLoadA,runLoadB,validA,validB,_,_,loadBPC,_,loadBStatus,_⟩:=
    two_actual_matrix_loads p larger profile thread O (e.execution.steps thread) (index+7)
      hexit published runPublished publishPC publishStatus
  change runNative p profile thread larger O (index+9)=loadB at runLoadB
  have loadBPC84 : loadB.pc=84:=by rw [loadBPC,publishPC]
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  obtain ⟨product,d,runProduct,validMma,productPC,_,productStatus,_,_⟩:=
    actual_mma_at_visit p larger profile thread O (e.execution.steps thread) (index+9)
      hexit loadB runLoadB loadBPC84 loadBRunning
  change runNative p profile thread larger O (index+10)=product at runProduct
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
  have publishedRunning : (runNative p profile thread larger O (index+7)).status=.running:=by
    rw [runPublished]
    exact publishStatus
  have publishedBound:=Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
    larger O (e.execution.steps thread) (index+7) hexit publishedRunning)
  obtain ⟨publishArrival,publishReturn,publishArrived,publishReturned⟩:=
    observed_barrier_pair_of_prefix p profile initial larger extension e w admitted thread (index+7) published
      publishedBound runPublished (copyB.instruction+2)
      (by
        change _∈(copyPublished p thread copyB).events
        rw [publication_actual_events]
        exact List.mem_append_right _ (by simp))
      (by
        change _∈(copyPublished p thread copyB).events
        rw [publication_actual_events]
        exact List.mem_append_right _ (by simp))
  have runTailBarrier:=MachineState.run_step_of_eval program (geometry p) thread profile larger O
    (index+10) product (tailBarrier p thread product)
    (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩) runProduct productRunning
    (by rw [productPC85];rfl) (actual_tail_barrier p larger profile thread O product)
  change runNative p profile thread larger O (index+11)=tailBarrier p thread product at runTailBarrier
  have tailRunning : (runNative p profile thread larger O (index+11)).status=.running:=by
    rw [runTailBarrier]
    exact productRunning
  have tailBound:=Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
    larger O (e.execution.steps thread) (index+11) hexit tailRunning)
  obtain ⟨reuseArrival,reuseReturn,reuseArrived,reuseReturned⟩:=
    observed_barrier_pair_of_prefix p profile initial larger extension e w admitted thread (index+11) (tailBarrier p thread product)
      tailBound runTailBarrier product.instruction
      (by
        change _∈product.events++[_,_]
        exact List.mem_append_right _ (by simp))
      (by
        change _∈product.events++[_,_]
        exact List.mem_append_right _ (by simp))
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
    rw [copyInstruction,guardFrame.2.2.1]
  have tailClock : product.instruction=s.instruction+10:=by
    rw [productClock,loadBClock,loadAClock,publishFrame.2.1,copyInstruction,guardFrame.2.2.1]
  rw [publishClock] at publishArrived publishReturned
  rw [tailClock] at reuseArrived reuseReturned
  exact ⟨publishArrival,publishReturn,reuseArrival,reuseReturn,
    publishArrived,publishReturned,reuseArrived,reuseReturned⟩

theorem actual_slice_barrier_pairs (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16) :
    ∃ publishArrival publishReturn reuseArrival reuseReturn,
      (w.graph e).barrierArrival? publishArrival=some (⟨(geometry p).threadId thread,75+15*slice+7,0,0⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierReturn? publishReturn=some (⟨(geometry p).threadId thread,75+15*slice+7,1,1⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierArrival? reuseArrival=some (⟨(geometry p).threadId thread,75+15*slice+11,0,0⟩,⟨0,none,true⟩) ∧
      (w.graph e).barrierReturn? reuseReturn=some (⟨(geometry p).threadId thread,75+15*slice+11,1,1⟩,⟨0,none,true⟩) := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨previous,accumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,_⟩:=
    actual_active_history p larger extension profile thread (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread)
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  have pairs:=actual_iteration_graph_barrier_pairs p profile initial larger extension e
    (extended_kernel_admitted p profile initial a b pre larger extension) complete w thread
    (75+15*slice) (launchReadParams p) _ _ (counterAt 0 slice) accumulator previous
    runPrevious pcPrevious statusPrevious regsPrevious (loop_active_before_tiles p.k slice before)
  have stillRunning : (runNative p profile thread larger (e.execution.oracle thread) (75+15*slice)).status=.running:=by
    rw [runPrevious]
    exact statusPrevious
  have clock:=MachineState.run_instruction_of_running program (geometry p) thread profile larger
    (e.execution.oracle thread) program_admitted (75+15*slice) stillRunning
  change (runNative p profile thread larger (e.execution.oracle thread) (75+15*slice)).instruction=75+15*slice+1 at clock
  rw [runPrevious] at clock
  simpa only [clock,Nat.add_assoc] using pairs

#print axioms observed_barrier_pair_of_prefix
#print axioms actual_iteration_graph_barrier_pairs
#print axioms actual_slice_barrier_pairs
end AmpereTiledMatmul.NativeFrame
