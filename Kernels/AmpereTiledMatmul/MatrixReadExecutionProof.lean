import Kernels.AmpereTiledMatmul.SharedReuseProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every selected ldmatrix component is a real memory read in the observed
execution. Its transfer size follows the common constructor, not row alignment. -/
theorem observed_matrix_data_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (index : Nat) (s next : MachineState) (spec : LdMatrixInstruction)
    (d : MachineState.LdMatrixData spec)
    (before : index≤e.execution.steps thread)
    (reached : runState p profile thread (e.execution.oracle thread) index=next)
    (valid : d.Valid s next (geometry p) thread (memory p) (e.execution.oracle thread))
    (i : Fin (2*spec.count.registers)) :
    ∃ id,
      (w.graph e).event? id=some (d.readEvent s (geometry p) thread i) ∧
      (w.graph e).programPoint id=some
        ⟨(geometry p).threadId thread,s.instruction,i.val+1,(d.order.rank i).val+1⟩ ∧
      (w.graph e).memory? id=some
        ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some (d.accesses i),none⟩ ∧
      (d.accesses i).footprint.size=spec.format.bytes ∧
      (d.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta := by
  have member : d.readEvent s (geometry p) thread i∈next.events:=by
    rw [valid.nextState]
    exact d.read_mem s (geometry p) thread i
  obtain ⟨id,actual⟩:=observed_event_of_prefix e admitted thread index before next reached _ member
  have eventHere : (w.graph e).event? id=some (d.readEvent s (geometry p) thread i):=actual w.rf w.co w.sc
  obtain ⟨baseValue,base,_,_,constructed,shared⟩:=
    MachineState.ldMatrixDataAccess_provenance s (geometry p) thread (memory p)
      (e.execution.oracle thread) spec d.values i (d.accesses i) (valid.accesses i)
  obtain ⟨address,_,_,_,size,_,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ constructed
  refine ⟨id,eventHere,?_,?_,size,shared⟩
  · simp [ExecutionGraph.programPoint,eventHere,MachineState.LdMatrixData.readEvent,
      Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.memory?,eventHere,MachineState.LdMatrixData.readEvent,Event.memory?]

/-- The actual active iteration supplies all eight A half reads and four B
half reads in the same unified graph and witness as its copies and barriers. -/
theorem actual_iteration_matrix_data_reads (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (index : Nat)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    ∃ (published loadA loadB : MachineState)
      (dA : MachineState.LdMatrixData loadAInstruction)
      (dB : MachineState.LdMatrixData loadBInstruction),
      dA.Valid published loadA (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      dB.Valid loadA loadB (geometry p) thread (memory p) (e.execution.oracle thread) ∧
      published.instruction=s.instruction+7 ∧ loadA.instruction=s.instruction+8 ∧
      (∀ i,∃ id,(w.graph e).event? id=some (dA.readEvent published (geometry p) thread i) ∧
        (w.graph e).programPoint id=some
          ⟨(geometry p).threadId thread,s.instruction+7,i.val+1,(dA.order.rank i).val+1⟩ ∧
        (dA.accesses i).footprint.size=2 ∧
        (dA.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta) ∧
      (∀ i,∃ id,(w.graph e).event? id=some (dB.readEvent loadA (geometry p) thread i) ∧
        (w.graph e).programPoint id=some
          ⟨(geometry p).threadId thread,s.instruction+8,i.val+1,(dB.order.rank i).val+1⟩ ∧
        (dB.accesses i).footprint.size=2 ∧
        (dB.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta) := by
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
  change runState p profile thread O (index+8)=loadA at runLoadA
  change runState p profile thread O (index+9)=loadB at runLoadB
  have loadAStatus : loadA.status=.running:=by rw [validA.nextState];exact publishStatus
  have loadBRunning : loadB.status=.running:=loadBStatus.trans publishStatus
  have loadABound : index+8≤e.execution.steps thread:=by
    apply Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O (e.execution.steps thread) (index+8) hexit _)
    change (runState p profile thread O (index+8)).status=.running
    rw [runLoadA];exact loadAStatus
  have loadBBound : index+9≤e.execution.steps thread:=by
    apply Nat.le_of_lt (MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O (e.execution.steps thread) (index+9) hexit _)
    change (runState p profile thread O (index+9)).status=.running
    rw [runLoadB];exact loadBRunning
  have publishClock : published.instruction=s.instruction+7:=by
    rw [publishFrame.2.1,copyInstruction,guardFrame.2.2.1]
  have loadAClock : loadA.instruction=s.instruction+8:=by
    rw [validA.nextState]
    change published.instruction+1=s.instruction+8
    rw [publishClock]
  refine ⟨published,loadA,loadB,dA,dB,validA,validB,publishClock,loadAClock,?_,?_⟩
  · intro i
    obtain ⟨id,eventHere,pointHere,_,size,shared⟩:=
      observed_matrix_data_read p profile initial e w admitted thread (index+8) published loadA
        loadAInstruction dA loadABound runLoadA validA i
    exact ⟨id,eventHere,by simpa only [publishClock] using pointHere,size,shared⟩
  · intro i
    obtain ⟨id,eventHere,pointHere,_,size,shared⟩:=
      observed_matrix_data_read p profile initial e w admitted thread (index+9) loadA loadB
        loadBInstruction dB loadBBound runLoadB validB i
    exact ⟨id,eventHere,by simpa only [loadAClock] using pointHere,size,shared⟩

#print axioms observed_matrix_data_read
#print axioms actual_iteration_matrix_data_reads
end AmpereTiledMatmul.Verification
