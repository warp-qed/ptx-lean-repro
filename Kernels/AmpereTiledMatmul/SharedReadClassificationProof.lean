import Kernels.AmpereTiledMatmul.SliceMatrixReadExecutionProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def SharedReadAt (p : Params) (thread : ThreadCoord (geometry p)) (instruction : Nat)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte) : Prop :=
  access.footprint.size=2 ∧
    event.kind=.memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩ ∧
    ∃ slot phase,
    event.origin=.program ⟨(geometry p).threadId thread,instruction,slot,phase⟩

theorem made_global_read_space (p : Params) (thread : ThreadCoord (geometry p))
    (raw : BitVec 64) (payload : EncodedScalar) (alignment : Nat)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .global raw payload alignment=.ok access) :
    access.footprint.space=.global p.launch.device := by
  obtain ⟨address,resolved,space,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  have expected : (memory p).addressing.resolve ((geometry p).threadId thread) .global raw=
      some ⟨.global p.launch.device,raw⟩:=by
    change some (⟨.global p.launch.device,BitVec.ofNat 64 (raw.toNat%2^64)⟩ : ByteAddress)=_
    rw [Nat.mod_eq_of_lt raw.isLt]
    simp [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have same:=Option.some.inj (resolved.symm.trans expected)
  subst address
  exact space

theorem copy_event_not_shared_read (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (O : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count instruction query : Nat)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte)
    (data : s.CpAsyncDataEvidence (geometry p) thread (memory p) O spec source destination count read write query)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈cpAsyncEvents ((geometry p).threadId thread) instruction read write)
    (memory : event.memory?=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared ((geometry p).threadId thread).cta) : False := by
  rcases data with ⟨_,rfl,_,_⟩ | ⟨_,payload,actual,_,made,rfl,_,_⟩
  · simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> cases memory
    cases reading
  · have global:=made_global_read_space p thread source payload spec.size.bytes actual made
    simp only [cpAsyncEvents,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at member
    rcases member with (rfl | rfl) | rfl
    · cases memory
    · cases memory;cases reading;rw [global] at shared;cases shared
    · cases memory;cases reading

theorem valid_matrix_read_size (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (O : Oracle) (spec : LdMatrixInstruction)
    (d : MachineState.LdMatrixData spec)
    (valid : d.Valid s next (geometry p) thread (memory p) O)
    (i : Fin (2*spec.count.registers)) :
    (d.accesses i).footprint.size=spec.format.bytes := by
  obtain ⟨_,_,_,_,made,_⟩:=MachineState.ldMatrixDataAccess_provenance s (geometry p) thread
    (memory p) O spec d.values i (d.accesses i) (valid.accesses i)
  obtain ⟨_,_,_,_,size,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ made
  exact size

/-- No shared read is hidden in copy, publication, MMA or tail control.
Every new shared read in the actual iteration is an actual 2-byte ldmatrix
component, at one of the two precise dynamic instruction positions. -/
theorem actual_iteration_shared_read_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runState p profile thread (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s)
    (active : loopInactive counter inputs.k=false)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈(runState p profile thread (e.execution.oracle thread) (index+15)).events)
    (memory : event.memory?=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared ((geometry p).threadId thread).cta) :
    event∈s.events ∨ SharedReadAt p thread (s.instruction+7) event access ∨
      SharedReadAt p thread (s.instruction+8) event access := by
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

  have publishClock : published.instruction=s.instruction+7:=by
    rw [publishFrame.2.1,copyInstruction,guardFrame.2.2.1]
  have loadAClock : loadA.instruction=s.instruction+8:=by
    rw [validA.nextState]
    change published.instruction+1=s.instruction+8
    rw [publishClock]
  rw [runTail] at member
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
                  · exact Or.inl (by rw [guardFrame.2.2.2.1] at member;exact member)
                  · exact False.elim (copy_event_not_shared_read p thread guarded O copyAInstruction _ _
                      16 guarded.instruction queryA readA writeA dataA event operation access copyAEvent memory reading shared)
                · exact False.elim (copy_event_not_shared_read p thread copyA O copyBInstruction _ _
                    8 (guarded.instruction+1) queryB readB writeB dataB event operation access copyBEvent memory reading shared)
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at publication
                rcases publication with rfl | rfl | rfl | rfl <;> cases memory
            · simp only [List.mem_singleton] at controlA
              subst event;cases memory
          · obtain ⟨i,_,rfl⟩:=List.mem_map.mp readsA
            cases memory
            cases reading
            refine Or.inr (Or.inl ⟨valid_matrix_read_size p thread published loadA O loadAInstruction dA validA i,rfl,i.val+1,(dA.order.rank i).val+1,?_⟩)
            rw [←publishClock]
        · simp only [List.mem_singleton] at controlB
          subst event;cases memory
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp readsB
        cases memory
        cases reading
        refine Or.inr (Or.inr ⟨valid_matrix_read_size p thread loadA loadB O loadBInstruction dB validB i,rfl,i.val+1,(dB.order.rank i).val+1,?_⟩)
        rw [←loadAClock]
    · simp only [List.mem_singleton] at fresh
      subst event;cases memory
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
    rcases fresh with rfl | rfl <;> cases memory

#print axioms copy_event_not_shared_read
#print axioms actual_iteration_shared_read_classification
end AmpereTiledMatmul.Verification
