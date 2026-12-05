import Kernels.AmpereTiledMatmul.GlobalWritePrefixProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem copy_evidence_write_shared (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (read : Option (MemoryAccess SymbolicByte))
    (write : MemoryAccess SymbolicByte) (query : Nat)
    (data : s.CpAsyncDataEvidence (geometry p) thread (memory p) O spec
      source destination count read write query) :
    write.footprint.space=.shared ((geometry p).threadId thread).cta := by
  rcases data with ⟨_,_,_,made⟩ | ⟨_,payload,actual,_,_,_,_,made⟩
  · exact made_shared_access_space p thread destination _ spec.size.bytes write made
  · exact made_shared_access_space p thread destination _ spec.size.bytes write made

theorem copy_events_no_global_write (p : Params) (thread : ThreadCoord (geometry p))
    (instruction : Nat) (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte)
    (shared : write.footprint.space=.shared ((geometry p).threadId thread).cta)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈cpAsyncEvents ((geometry p).threadId thread) instruction read write)
    (memory : event.memory?=some operation) (written : operation.write=some access)
    (global : access.footprint.space=.global p.launch.device) : False := by
  cases read <;> simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at member
  all_goals rcases member with fresh | fresh
  all_goals try solve | subst event;cases memory
  all_goals try solve | subst event;cases memory;cases written;rw [shared] at global;cases global
  all_goals rcases fresh with fresh | fresh
  all_goals subst event;cases memory
  all_goals cases written

theorem two_copy_global_writes_inherited (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (readA readB : Option (MemoryAccess SymbolicByte))
    (writeA writeB : MemoryAccess SymbolicByte)
    (events : next.events=s.events++
      cpAsyncEvents ((geometry p).threadId thread) s.instruction readA writeA++
      cpAsyncEvents ((geometry p).threadId thread) (s.instruction+1) readB writeB)
    (sharedA : writeA.footprint.space=.shared ((geometry p).threadId thread).cta)
    (sharedB : writeB.footprint.space=.shared ((geometry p).threadId thread).cta) :
    GlobalWritesFrom p s next := by
  intro event operation access member memory write global
  rw [events] at member
  rcases List.mem_append.mp member with earlier | freshB
  · rcases List.mem_append.mp earlier with old | freshA
    · exact old
    · exact False.elim (copy_events_no_global_write p thread s.instruction readA writeA sharedA
        event operation access freshA memory write global)
  · exact False.elim (copy_events_no_global_write p thread (s.instruction+1) readB writeB sharedB
      event operation access freshB memory write global)

theorem publication_global_writes_inherited (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    GlobalWritesFrom p s (copyPublished p thread s) := by
  have commit:=evalOpcode_global_writes_inherited p profile thread O s (copyCommitted p thread s)
    (.asyncCommit .copy) rfl (actual_copy_commit p profile thread O s)
  have wait:=evalOpcode_global_writes_inherited p profile thread O (copyCommitted p thread s)
    (copyWaited p thread s) (.asyncWait ⟨.copy,0,.full⟩) rfl (actual_copy_wait p profile thread O s)
  have barrier:=evalOpcode_global_writes_inherited p profile thread O (copyWaited p thread s)
    (copyPublished p thread s) (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)
    rfl (actual_copy_barrier p profile thread O s)
  exact GlobalWritesFrom.trans p commit (GlobalWritesFrom.trans p wait barrier)

theorem ldmatrix_global_writes_inherited (p : Params) (thread : ThreadCoord (geometry p))
    (spec : LdMatrixInstruction) (d : MachineState.LdMatrixData spec) (s : MachineState) :
    GlobalWritesFrom p s (d.next s (geometry p) thread) := by
  intro event operation access member memory write global
  rw [d.emitted_events] at member
  rcases List.mem_append.mp member with earlier | reads
  · rcases List.mem_append.mp earlier with old | control
    · exact old
    · simp only [List.mem_singleton] at control
      subst event
      cases memory
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp reads
    cases memory
    cases write

theorem mma_global_writes_inherited (p : Params) (thread : ThreadCoord (geometry p))
    (spec : Mma16816Instruction) (d : MachineState.MmaData) (s : MachineState) :
    GlobalWritesFrom p s (d.next s (geometry p) thread spec) := by
  intro event operation access member memory write global
  rw [d.emitted_event] at member
  rcases List.mem_append.mp member with old | fresh
  · exact old
  · simp only [List.mem_singleton] at fresh
    subst event
    cases memory

theorem tail_global_writes_inherited (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (a b : BitVec 64) (counter : Word) :
    GlobalWritesFrom p s (tailPrefix p thread s a b counter 4) := by
  intro event operation access member memory write global
  change event∈s.events++[_,_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact old
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl <;> cases memory

theorem actual_iteration_global_writes_inherited (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    GlobalWritesFrom p s (runState p profile thread (e.execution.oracle thread) (index+15)) := by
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
  have guard:=global_writes_from_events_eq p s guarded guardFrame.2.2.2.1
  have sharedA:=copy_evidence_write_shared p thread guarded O copyAInstruction _ _ 16 readA writeA queryA dataA
  have sharedB:=copy_evidence_write_shared p thread copyA O copyBInstruction _ _ 8 readB writeB queryB dataB
  have copies:=two_copy_global_writes_inherited p thread guarded copyB readA readB writeA writeB
    copyEvents sharedA sharedB
  have publication:=publication_global_writes_inherited p profile thread O copyB
  have firstLoad : GlobalWritesFrom p published loadA:=by
    rw [validA.nextState]
    exact ldmatrix_global_writes_inherited p thread loadAInstruction dA published
  have secondLoad : GlobalWritesFrom p loadA loadB:=by
    rw [validB.nextState]
    exact ldmatrix_global_writes_inherited p thread loadBInstruction dB loadA
  have matrix : GlobalWritesFrom p loadB product:=by
    rw [validMma.2.2.2.2.2.2]
    exact mma_global_writes_inherited p thread mmaInstruction d loadB
  exact GlobalWritesFrom.trans p guard (GlobalWritesFrom.trans p copies
    (GlobalWritesFrom.trans p publication (GlobalWritesFrom.trans p firstLoad
      (GlobalWritesFrom.trans p secondLoad (GlobalWritesFrom.trans p matrix
        (tail_global_writes_inherited p thread product a b counter))))))

theorem actual_history_global_writes_inherited (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      GlobalWritesFrom p s (runState p profile thread (e.execution.oracle thread) (index+15*count)) := by
  intro count
  induction count with
  | zero=>
    intro _
    rw [Nat.mul_zero,Nat.add_zero,hstart]
    exact GlobalWritesFrom.refl p s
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
    have stepFrame:=actual_iteration_global_writes_inherited p profile initial e complete thread
      (index+15*count) inputs (pointerAt a count) (pointerAt b count) (counterAt counter count)
      previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious (active count (by omega))
    have time : index+15*count+15=index+15*(count+1):=by omega
    rw [time] at stepFrame
    rw [runPrevious] at previousFrame
    exact GlobalWritesFrom.trans p previousFrame stepFrame

#print axioms copy_events_no_global_write
#print axioms publication_global_writes_inherited
#print axioms ldmatrix_global_writes_inherited
#print axioms mma_global_writes_inherited
#print axioms actual_iteration_global_writes_inherited
#print axioms actual_history_global_writes_inherited
end AmpereTiledMatmul.Verification
