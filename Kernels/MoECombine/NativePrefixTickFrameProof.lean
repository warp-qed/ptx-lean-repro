import Kernels.MoECombine.NativeRunFrameStates

namespace MoECombine.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem tick_load (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s : MachineState) (index : Nat) (load : ScalarLoad)
    (running : s.status=.running) (pc : s.pc=index)
    (fetch : program[index]?=some ⟨none,.load load⟩) :
    MachineState.tick program (geometry p) thread profile environment oracle s=
      match s.evalLoad (geometry p) thread environment oracle load with
      | .ok next => next | .error reason => {s with status:=.fault reason} := by
  subst index
  simp only [MachineState.tick,running,fetch,MachineState.step,MachineState.evalOpcode]
  all_goals rfl

private theorem tick_scalar (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s next : MachineState) (index : Nat) (opcode : ScalarOpcode)
    (running : s.status=.running) (pc : s.pc=index)
    (fetch : program[index]?=some ⟨none,.scalar opcode⟩)
    (result : s.evalScalar (geometry p) thread profile oracle opcode=.ok next) :
    MachineState.tick program (geometry p) thread profile environment oracle s=next := by
  subst index
  simp only [MachineState.tick,running,fetch,MachineState.step,MachineState.evalOpcode,result]

private theorem tick_store (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s : MachineState) (index : Nat) (store : ScalarStore)
    (running : s.status=.running) (pc : s.pc=index)
    (fetch : program[index]?=some ⟨none,.store store⟩) :
    MachineState.tick program (geometry p) thread profile environment oracle s=
      match s.evalStore (geometry p) thread environment store with
      | .ok next => next | .error reason => {s with status:=.fault reason} := by
  subst index
  simp only [MachineState.tick,running,fetch,MachineState.step,MachineState.evalOpcode]
  all_goals rfl

/-- Every state of the original run has the same actual next tick under
the extension. The reachable-state invariant is derived, not assumed in Pre. -/
theorem prefix_tick (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (s : MachineState)
    (known : Prefix p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread s) :
    Prefix p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread
        (MachineState.tick program (geometry p) thread profile (memory p) oracle s) ∧
      MachineState.tick program (geometry p) thread profile (memory p) oracle s=
        MachineState.tick program (geometry p) thread profile larger oracle s := by
  let entry:=entryState p thread
  have entryFrame:=parameter_prefix_frame p thread (parameterArguments p) 5 (by omega)
  have parameters (slot : ParameterSlot) : entry.registers (slotDst slot)=some (parameterArguments p slot).value:=
    parameter_prefix_register p thread (parameterArguments p) slot
  have scalarCase (current next : MachineState) (index : Nat) (opcode : ScalarOpcode)
      (running : current.status=.running) (pc : current.pc=index)
      (fetch : program[index]?=some ⟨none,.scalar opcode⟩)
      (result : current.evalScalar (geometry p) thread profile oracle opcode=.ok next)
      (nextKnown : Prefix p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread next) :
      Prefix p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread
          (MachineState.tick program (geometry p) thread profile (memory p) oracle current) ∧
        MachineState.tick program (geometry p) thread profile (memory p) oracle current=
          MachineState.tick program (geometry p) thread profile larger oracle current:=by
    rw [tick_scalar p thread profile _ oracle current next index opcode running pc fetch result,
      tick_scalar p thread profile larger oracle current next index opcode running pc fetch result]
    exact ⟨nextKnown,rfl⟩
  have addressFrame (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (count : Nat) (small : count≤7) :
      (addressState p thread count).pc=17+count ∧ (addressState p thread count).status=.running:=by
    have guard:=active_guard_frame p thread entry p.arena.n p.arena.h activeRow activeCol
    have frame:=address_prefix_frame (afterColGuard p thread entry p.arena.n p.arena.h)
      (rowWord p thread) (colWord p thread) p.arena.h
      (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8) count small
    refine ⟨?_,frame.2.1.trans (guard.2.1.trans entryFrame.2.1)⟩
    calc (addressState p thread count).pc=(afterColGuard p thread entry p.arena.n p.arena.h).pc+count:=frame.1
      _=(entry.pc+12)+count:=congrArg (fun pc=>pc+count) guard.1
      _=17+count:=by change ((parameterPrefix p thread (parameterArguments p) 5).pc+12)+count=_;rw [entryFrame.1]
  have addressCase (activeRow : rowInactive p thread p.arena.n=false)
      (activeCol : colInactive p thread p.arena.h=false) (count : Nat) (small : count<7) :
      Prefix p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread
          (MachineState.tick program (geometry p) thread profile (memory p) oracle (addressState p thread count)) ∧
        MachineState.tick program (geometry p) thread profile (memory p) oracle (addressState p thread count)=
          MachineState.tick program (geometry p) thread profile larger oracle (addressState p thread count):=by
    have frame:=addressFrame activeRow activeCol count (by omega)
    have indices:=guard_indices p thread entry p.arena.n p.arena.h
    have guardParameters (slot : ParameterSlot) :
        (afterColGuard p thread entry p.arena.n p.arena.h).registers (slotDst slot)=
          some (parameterArguments p slot).value:=by
      rw [guard_keeps_parameter_registers];exact parameters slot
    exact scalarCase _ _ (17+count) (addressOpcode ⟨count,small⟩) frame.2 frame.1
      (address_source_fetch ⟨count,small⟩)
      (actual_address_step p profile thread oracle _ (rowWord p thread) (colWord p thread) p.arena.h
        (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8) ⟨count,small⟩
        indices.2 indices.1 (guardParameters 4) (guardParameters 0) (guardParameters 1) (guardParameters 2))
      (Prefix.addresses activeRow activeCol (count+1) (by omega))
  cases known with
  | parameters count small=>
    by_cases before : count<5
    · let slot : ParameterSlot:=⟨count,before⟩
      let current:=parameterPrefix p thread (parameterArguments p) count
      have frame:=parameter_prefix_frame p thread (parameterArguments p) count small
      have old:=actual_parameter_load p thread current slot oracle
      rw [tick_load p thread profile _ oracle current count (parameterLoad slot) frame.2.1 frame.1 (source_parameter_fetch slot),
        tick_load p thread profile larger oracle current count (parameterLoad slot) frame.2.1 frame.1 (source_parameter_fetch slot),
        old,extension.evalLoad current _ (geometry p) thread oracle (parameterLoad slot) old]
      refine ⟨?_,rfl⟩
      simpa only [parameterPrefix,dif_pos before] using
        (Prefix.parameters (p:=p) (safe:=buffer_no_wrap p initial first second pre) (rowBound:=pre.rowNoWrap)
          (colBound:=pre.columnNoWrap) (thread:=thread) (count+1) (by omega))
    · have equal : count=5:=by omega
      subst count
      exact scalarCase entry _ 5 (coordinateOpcode 0) rfl rfl (coordinate_source_fetch 0)
        (actual_coordinate_step p profile thread oracle entry 0) (Prefix.coordinates 1 (by omega))
  | coordinates count small=>
    by_cases before : count<8
    · have frame:=coordinate_prefix_frame p thread entry count small
      exact scalarCase _ _ (5+count) (coordinateOpcode ⟨count,before⟩)
        (frame.2.1.trans entryFrame.2.1) (by rw [frame.1,entryFrame.1]) (coordinate_source_fetch ⟨count,before⟩)
        (actual_coordinate_step p profile thread oracle entry ⟨count,before⟩)
        (Prefix.coordinates (count+1) (by omega))
    · have equal : count=8:=by omega
      subst count
      exact scalarCase _ _ 13 (.compare .ge (.unsigned .w32) 0 none (.register 11) (.register 2) none)
        rfl rfl rfl (actual_row_compare p profile thread oracle entry p.arena.n (parameters 3)) Prefix.rowCompared
  | rowCompared=>
    have old:=actual_row_branch p profile thread oracle entry p.arena.n rfl
    have before : MachineState.tick program (geometry p) thread profile (memory p) oracle
        (afterRowCompare p thread entry p.arena.n)=afterRowGuard p thread entry p.arena.n:=old
    have after : MachineState.tick program (geometry p) thread profile larger oracle
        (afterRowCompare p thread entry p.arena.n)=afterRowGuard p thread entry p.arena.n:=old
    rw [before,after];exact ⟨Prefix.rowGuard,rfl⟩
  | rowGuard=>
    cases activeRow : rowInactive p thread p.arena.n with
    | false=>
      have running : (afterRowGuard p thread entry p.arena.n).status=.running:=by
        simp [afterRowGuard,afterRowCompare,activeRow,MachineState.write,MachineState.advance];rfl
      have pc : (afterRowGuard p thread entry p.arena.n).pc=15:=by
        simp [afterRowGuard,afterRowCompare,activeRow,MachineState.write,MachineState.advance];rfl
      exact scalarCase _ _ 15 (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 3) none)
        running pc rfl (actual_col_compare p profile thread oracle entry p.arena.n p.arena.h (parameters 4) activeRow)
        (Prefix.colCompared activeRow)
    | true=>
      let current:=afterRowGuard p thread entry p.arena.n
      have running : current.status=.running:=by
        simp [current,afterRowGuard,afterRowCompare,activeRow,MachineState.write,MachineState.advance];rfl
      have pc : current.pc=28:=by simp [current,afterRowGuard,activeRow]
      exact scalarCase current (exitResult p thread current) 28 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | colCompared activeRow=>
    have old:=actual_col_branch p profile thread oracle entry p.arena.n p.arena.h rfl activeRow
    have running : (afterColCompare p thread entry p.arena.n p.arena.h).status=.running:=by
      simp only [afterColCompare,afterRowGuard,afterRowCompare,activeRow,Bool.false_eq_true,reduceIte,
        MachineState.write,MachineState.advance];rfl
    have pc : (afterColCompare p thread entry p.arena.n p.arena.h).pc=16:=by
      simp only [afterColCompare,afterRowGuard,afterRowCompare,activeRow,Bool.false_eq_true,reduceIte,
        MachineState.write,MachineState.advance];rfl
    have before : MachineState.tick program (geometry p) thread profile (memory p) oracle
        (afterColCompare p thread entry p.arena.n p.arena.h)=afterColGuard p thread entry p.arena.n p.arena.h:=by
      simp only [MachineState.tick,running,pc]
      exact old
    have after : MachineState.tick program (geometry p) thread profile larger oracle
        (afterColCompare p thread entry p.arena.n p.arena.h)=afterColGuard p thread entry p.arena.n p.arena.h:=by
      simp only [MachineState.tick,running,pc]
      exact old
    rw [before,after];exact ⟨Prefix.colGuard activeRow,rfl⟩
  | colGuard activeRow=>
    cases activeCol : colInactive p thread p.arena.h with
    | false=>exact addressCase activeRow activeCol 0 (by omega)
    | true=>
      let current:=afterColGuard p thread entry p.arena.n p.arena.h
      have running : current.status=.running:=by
        simp [current,afterColGuard,afterColCompare,afterRowGuard,afterRowCompare,activeRow,activeCol,
          MachineState.write,MachineState.advance];rfl
      have pc : current.pc=28:=by simp [current,afterColGuard,activeCol]
      exact scalarCase current (exitResult p thread current) 28 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | addresses activeRow activeCol count small=>
    by_cases before : count<7
    · exact addressCase activeRow activeCol count before
    · have equal : count=7:=by omega
      subst count
      have frame:=addressFrame activeRow activeCol 7 (by omega)
      have register:=address_registers (afterColGuard p thread entry p.arena.n p.arena.h)
        (rowWord p thread) (colWord p thread) p.arena.h (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
      have pointer:=pointer_of_register p thread (addressState p thread 7) 37 _ register.1
      change (addressState p thread 7).memoryPointer (geometry p) thread ⟨.register 37,0⟩=
        .ok (bufferPointer p 0+byteOffset (rowWord p thread) (colWord p thread) p.arena.h) at pointer
      rw [data_pointer_closed p thread 0 pre.rowNoWrap pre.columnNoWrap] at pointer
      rw [tick_load p thread profile _ oracle _ 24 _ frame.2 frame.1 (data_source_fetch 0),
        tick_load p thread profile larger oracle _ 24 _ frame.2 frame.1 (data_source_fetch 0)]
      rcases data_load_cases p initial first second pre larger extension _ thread oracle activeRow activeCol 0 70 _ pointer with
        ⟨reason,old,new⟩|⟨value,old,new⟩
      · rw [old,new];exact ⟨Prefix.fault _ reason rfl,rfl⟩
      · rw [old,new];exact ⟨Prefix.first activeRow activeCol value,rfl⟩
  | first activeRow activeCol left=>
    let current:=firstState p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread activeRow activeCol left
    have frame:=addressFrame activeRow activeCol 7 (by omega)
    have running : current.status=.running:=frame.2
    have pc : current.pc=25:=by change (addressState p thread 7).pc+1=25;rw [frame.1]
    have register:=address_registers (afterColGuard p thread entry p.arena.n p.arena.h)
      (rowWord p thread) (colWord p thread) p.arena.h (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
    have kept : current.registers 38=some (.bits 64 (p.arena.pointer 7+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)):=by
      simpa [current,firstState,RealMemory.readResult,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using register.2.1
    have pointer:=pointer_of_register p thread current 38 _ kept
    change current.memoryPointer (geometry p) thread ⟨.register 38,0⟩=
      .ok (bufferPointer p 1+byteOffset (rowWord p thread) (colWord p thread) p.arena.h) at pointer
    rw [data_pointer_closed p thread 1 pre.rowNoWrap pre.columnNoWrap] at pointer
    rw [tick_load p thread profile _ oracle current 25 _ running pc (data_source_fetch 1),
      tick_load p thread profile larger oracle current 25 _ running pc (data_source_fetch 1)]
    rcases data_load_cases p initial first second pre larger extension current thread oracle activeRow activeCol 1 71 _ pointer with
      ⟨reason,old,new⟩|⟨value,old,new⟩
    · rw [old,new];exact ⟨Prefix.fault _ reason rfl,rfl⟩
    · rw [old,new];exact ⟨Prefix.both activeRow activeCol left value,rfl⟩
  | both activeRow activeCol left right=>
    let current:=bothState p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread activeRow activeCol left right
    have frame:=addressFrame activeRow activeCol 7 (by omega)
    have running : current.status=.running:=frame.2
    have pc : current.pc=26:=by change (addressState p thread 7).pc+1+1=26;rw [frame.1]
    have leftHere : current.registers 70=some (.real .f32 left):=by
      simp [current,bothState,firstState,RealMemory.readResult,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put]
    have rightHere : current.registers 71=some (.real .f32 right):=by
      simp [current,bothState,RealMemory.readResult,MachineState.write,PTX.put]
    exact scalarCase current _ 26 (.realBinary .add .f32 ⟨none,.precise,false,false⟩ 72 (.register 70) (.register 71))
      running pc (data_source_fetch 2) (actual_sum p profile thread oracle current left right leftHere rightHere)
      (Prefix.summed activeRow activeCol left right)
  | summed activeRow activeCol left right=>
    let current:=sumState (bothState p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread activeRow activeCol left right) left right
    let access:=activeAccess p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap
      thread activeRow activeCol 2 (realBytes .f32 (left+right))
    have frame:=addressFrame activeRow activeCol 7 (by omega)
    have running : current.status=.running:=frame.2
    have pc : current.pc=27:=by change (addressState p thread 7).pc+1+1+1=27;rw [frame.1]
    have register:=address_registers (afterColGuard p thread entry p.arena.n p.arena.h)
      (rowWord p thread) (colWord p thread) p.arena.h (p.arena.pointer 6) (p.arena.pointer 7) (p.arena.pointer 8)
    have kept : current.registers 39=some (.bits 64 (p.arena.pointer 8+byteOffset (rowWord p thread) (colWord p thread) p.arena.h)):=by
      simpa [current,sumState,bothState,firstState,RealMemory.readResult,MachineState.write,MachineState.advance,MachineState.emitMemory,PTX.put] using register.2.2
    have pointer:=pointer_of_register p thread current 39 _ kept
    change current.memoryPointer (geometry p) thread ⟨.register 39,0⟩=
      .ok (bufferPointer p 2+byteOffset (rowWord p thread) (colWord p thread) p.arena.h) at pointer
    rw [data_pointer_closed p thread 2 pre.rowNoWrap pre.columnNoWrap] at pointer
    have valueHere : current.operand (geometry p) thread (.register 72)=.ok (.real .f32 (left+right)):=by
      simp [current,sumState,MachineState.operand,MachineState.write,PTX.put]
    have made:=buffer_access_valid p initial first second pre thread 2
      ⟨row p thread*p.arena.h.toNat+col p thread,active_cell_lt p initial first second pre thread activeRow activeCol⟩
      (realBytes .f32 (left+right))
    have old:=RealMemory.actual_store (geometry p) thread (memory p) current (.register 72) ⟨.register 39,0⟩
      _ (left+right) access pointer valueHere made rfl
      (MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl)
    rw [tick_store p thread profile _ oracle current 27 _ running pc (data_source_fetch 3),old,
      tick_store p thread profile larger oracle current 27 _ running pc (data_source_fetch 3),
      extension.evalStore current _ (geometry p) thread _ old]
    exact ⟨Prefix.stored activeRow activeCol left right,rfl⟩
  | stored activeRow activeCol left right=>
    let current:=storedState p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread activeRow activeCol left right
    have frame:=addressFrame activeRow activeCol 7 (by omega)
    have running : current.status=.running:=frame.2
    have pc : current.pc=28:=by change (addressState p thread 7).pc+1+1+1+1=28;rw [frame.1]
    exact scalarCase current (exitResult p thread current) 28 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | exited current stopped=>
    rw [MachineState.tick_exited _ _ _ _ _ _ _ stopped,MachineState.tick_exited _ _ _ _ larger _ _ stopped]
    exact ⟨Prefix.exited _ stopped,rfl⟩
  | fault current reason stopped=>
    rw [MachineState.tick_fault _ _ _ _ _ _ _ reason stopped,MachineState.tick_fault _ _ _ _ larger _ _ reason stopped]
    exact ⟨Prefix.fault _ reason stopped,rfl⟩

#print axioms prefix_tick
end
end MoECombine.NativeFrame
