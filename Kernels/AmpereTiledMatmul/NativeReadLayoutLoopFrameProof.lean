import Kernels.AmpereTiledMatmul.NativeGlobalWriteLoopFrameProof
import Kernels.AmpereTiledMatmul.NonCReadSliceProof

namespace AmpereTiledMatmul.NativeReadLayout
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A use-side read invariant for the original layout of the CURRENT source
program. Actual completed source evaluation suffices; no Consistent witness
or expected numerical answers are assumed. This is not another interpreter. -/
theorem active_entry_reads_outside_C (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) 75) := by
  have extension : Source.NativeMemoryExtends (memory p) (memory p):=⟨rfl,rfl,fun _ _ h=>h⟩
  have entry:=NativeFrame.actual_active_entry_normal_form p (memory p) extension profile thread (e.execution.oracle thread) active
  change runState p profile thread (e.execution.oracle thread) 75=_ at entry
  rw [entry]
  let s6:=runState p profile thread (e.execution.oracle thread) 6
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  exact reads_outside_C_of_events_eq p _ _
    (complete_parameter_reads_outside_C p profile thread (e.execution.oracle thread) (e.execution.steps thread) (complete thread))
    (shared.trans (copies.trans tile))

theorem actual_slice_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (matrixA : Matrix p.m.toNat p.k.toNat) (matrixB : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (tileActive : tileInactive p thread p.m p.n=false)
    (slice : Nat) (before : slice<p.k.toNat/16)
    (old : ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*slice))) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*(slice+1))) := by
  obtain ⟨entry,runEntry,entryPC,entryStatus,entryRegs,_⟩:=
    NativeFrame.actual_active_entry p (memory p) (by exact ⟨rfl,rfl,fun _ _ h=>h⟩) profile thread (e.execution.oracle thread) tileActive
  obtain ⟨s,accumulator,hstart,hpc,hs,regs,_⟩:=
    NativeFrame.actual_active_history p (memory p) (by exact ⟨rfl,rfl,fun _ _ h=>h⟩) profile thread
      (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread)
      (launchReadParams p) _ _ 0 (fun _=>0) entry runEntry entryPC entryStatus entryRegs slice
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier (by omega))
  change runState p profile thread (e.execution.oracle thread) (75+15*slice)=s at hstart
  let index:=75+15*slice
  let inputs:=launchReadParams p
  let a:=pointerAt (aCopySource p thread p.n p.k p.a) slice
  let b:=pointerAt (bCopySource p thread p.n p.k p.b) slice
  let counter:=counterAt 0 slice
  have active : loopInactive counter inputs.k=false:=loop_active_before_tiles p.k slice before
  rw [hstart] at old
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

  obtain ⟨_,accessA,_,readEqA,_,_,allocationA⟩:=a_copy_read_allocation p initial matrixA matrixB pre
    thread tileActive slice before guarded O readA writeA queryA dataA
  obtain ⟨_,accessB,_,readEqB,_,_,allocationB⟩:=b_copy_read_allocation p initial matrixA matrixB pre
    thread tileActive slice before copyA O readB writeB queryB dataB
  rw [readEqA,readEqB] at copyEvents
  have time : 75+15*(slice+1)=index+15:=by dsimp only [index];omega
  rw [time,runTail]
  intro event operation access physical value member memory reading actual
  change event∈product.events++[_,_] at member
  rcases List.mem_append.mp member with member | fresh
  · rw [validMma.2.2.2.2.2.2,d.emitted_event] at member
    rcases List.mem_append.mp member with member | fresh
    · rw [validB.nextState,dB.emitted_events] at member
      rcases List.mem_append.mp member with earlier | readsB
      · rcases List.mem_append.mp earlier with member | controlB
        · rw [validA.nextState,dA.emitted_events] at member
          rcases List.mem_append.mp member with earlier | readsA
          · rcases List.mem_append.mp earlier with member | controlA
            · change event∈(copyPublished p thread copyB).events at member
              rw [publication_actual_events] at member
              rcases List.mem_append.mp member with member | publication
              · rw [copyEvents] at member
                rcases List.mem_append.mp member with earlier | copyBEvent
                · rcases List.mem_append.mp earlier with member | copyAEvent
                  · exact old event operation access physical value
                      (by rw [guardFrame.2.2.2.1] at member;exact member) memory reading actual
                  · simp only [cpAsyncEvents,List.mem_append,List.mem_singleton] at copyAEvent
                    rcases copyAEvent with (rfl | rfl) | rfl
                    · cases memory
                    · cases memory;cases reading
                      have allocation:=allocationA physical value actual
                      omega
                    · cases memory;cases reading
                · simp only [cpAsyncEvents,List.mem_append,List.mem_singleton] at copyBEvent
                  rcases copyBEvent with (rfl | rfl) | rfl
                  · cases memory
                  · cases memory;cases reading
                    have allocation:=allocationB physical value actual
                    omega
                  · cases memory;cases reading
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at publication
                rcases publication with rfl | rfl | rfl | rfl <;> cases memory
            · simp only [List.mem_singleton] at controlA
              subst event;cases memory
          · obtain ⟨i,_,rfl⟩:=List.mem_map.mp readsA
            cases memory;cases reading
            obtain ⟨_,_,_,_,_,sharedRead⟩:=MachineState.ldMatrixDataAccess_provenance published (geometry p)
              thread (AmpereTiledMatmul.memory p) O loadAInstruction dA.values i (dA.accesses i) (validA.accesses i)
            have bound:=shared_access_allocation_ge_four p thread _ sharedRead physical value actual
            omega
        · simp only [List.mem_singleton] at controlB
          subst event;cases memory
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp readsB
        cases memory;cases reading
        obtain ⟨_,_,_,_,_,sharedRead⟩:=MachineState.ldMatrixDataAccess_provenance loadA (geometry p)
          thread (AmpereTiledMatmul.memory p) O loadBInstruction dB.values i (dB.accesses i) (validB.accesses i)
        have bound:=shared_access_allocation_ge_four p thread _ sharedRead physical value actual
        omega
    · simp only [List.mem_singleton] at fresh
      subst event;cases memory
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl <;> cases memory

theorem active_loop_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  have each (count : Nat) : count≤p.k.toNat/16 →
      ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*count)):=by
    induction count with
    | zero=>
      intro _
      simpa only [Nat.mul_zero,Nat.add_zero] using
        active_entry_reads_outside_C p profile initial e complete thread active
    | succ count ih=>
      intro bound
      exact actual_slice_reads_outside_C p profile initial a b pre e complete
        thread active count (by omega) (ih (by omega))
  exact each _ (by rfl)

#print axioms actual_slice_reads_outside_C
#print axioms active_loop_reads_outside_C
end AmpereTiledMatmul.NativeReadLayout
