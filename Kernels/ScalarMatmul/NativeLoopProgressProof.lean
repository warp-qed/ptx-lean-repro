import Kernels.ScalarMatmul.NativeLoopScalarProgressProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 7000000

private theorem tick_load_form (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s : MachineState) (index : Nat) (load : ScalarLoad)
    (running : s.status=.running) (pc : s.pc=index) (fetch : program[index]?=some ⟨none,.load load⟩) :
    MachineState.tick program (geometry p) thread profile environment oracle s=
      match s.evalLoad (geometry p) thread environment oracle load with
      | .ok next => next | .error reason => {s with status:=.fault reason} := by
  subst index
  simp only [MachineState.tick,running,fetch,MachineState.step,MachineState.evalOpcode]
  all_goals rfl

private theorem tick_store_form (p : Params) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s : MachineState) (index : Nat) (store : ScalarStore)
    (running : s.status=.running) (pc : s.pc=index) (fetch : program[index]?=some ⟨none,.store store⟩) :
    MachineState.tick program (geometry p) thread profile environment oracle s=
      match s.evalStore (geometry p) thread environment store with
      | .ok next => next | .error reason => {s with status:=.fault reason} := by
  subst index
  simp only [MachineState.tick,running,fetch,MachineState.step,MachineState.evalOpcode]
  all_goals rfl

section Loads
variable (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p)) (profile : MachineProfile)
    (oracle : Oracle) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (h : ActiveHistory p thread oracle)

include pre extension in
theorem active_read_a_tick (active : h.history.length<p.k.toNat) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (guardState p thread oracle h)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle (guardState p thread oracle h)=
      MachineState.tick program (geometry p) thread profile larger oracle (guardState p thread oracle h) := by
  let current := guardState p thread oracle h
  let cell : Fin (p.elements (matrixBuffer .a)) :=
    ⟨matrixCell p thread h.history.length .a,matrix_cell_bound p initial a b pre thread oracle h active .a⟩
  have pointer : current.memoryPointer (geometry p) thread (inputLoad .a).address=
      .ok (elementAddress p (matrixBuffer .a) cell.val) :=
    (guard_input_pointer p thread oracle h active .a).trans
      (congrArg Except.ok (matrix_pointer_closed p initial a b pre thread h.history.length .a))
  have frame := guard_active_metadata p thread oracle h active
  have oldTick := tick_load_form p thread profile (memory p) oracle current 29 (inputLoad .a)
    frame.2 frame.1 (input_source_fetch .a)
  have newTick := tick_load_form p thread profile larger oracle current 29 (inputLoad .a)
    frame.2 frame.1 (input_source_fetch .a)
  rcases data_load_cases p initial a b pre larger extension current thread oracle .a cell pointer with
    ⟨reason,old,new⟩ | ⟨value,answer,old,new⟩
  · exact loop_tick_result p thread profile oracle larger current _
      (by simpa only [old] using oldTick) (by simpa only [new] using newTick) (LoopPrefix.fault _ reason rfl)
  · have source : oracle (loopState p thread h.history).query=.scalar (.real .f32 value) := by
      simpa only [current,guard_state_query] using answer
    exact loop_tick_result p thread profile oracle larger current _
      (by simpa only [old] using oldTick) (by simpa only [new] using newTick)
      (LoopPrefix.readA h active value _ source (actual_input_access p initial a b pre thread oracle h active .a value))

include pre extension in
theorem active_read_b_tick (active : h.history.length<p.k.toNat) (valueA : ℝ) (readA : MemoryAccess SymbolicByte)
    (answerA : oracle (loopState p thread h.history).query=.scalar (.real .f32 valueA))
    (madeA : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (matrixPointer p thread h.history.length .a) ⟨4,by decide,realBytes .f32 valueA⟩ 4=.ok readA) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (firstReadState p thread oracle h valueA readA)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle (firstReadState p thread oracle h valueA readA)=
      MachineState.tick program (geometry p) thread profile larger oracle (firstReadState p thread oracle h valueA readA) := by
  let current := firstReadState p thread oracle h valueA readA
  let cell : Fin (p.elements (matrixBuffer .b)) :=
    ⟨matrixCell p thread h.history.length .b,matrix_cell_bound p initial a b pre thread oracle h active .b⟩
  have pointer : current.memoryPointer (geometry p) thread (inputLoad .b).address=
      .ok (elementAddress p (matrixBuffer .b) cell.val) :=
    (first_read_b_pointer p thread oracle h active valueA readA).trans
      (congrArg Except.ok (matrix_pointer_closed p initial a b pre thread h.history.length .b))
  have base := guard_active_metadata p thread oracle h active
  have first := input_read_frame p thread (guardState p thread oracle h) .a valueA readA
  have pc : current.pc=30 := by
    calc
      _=(guardState p thread oracle h).pc+1 := first.1
      _=30 := by rw [base.1]
  have running : current.status=.running := first.2.1.trans base.2
  have oldTick := tick_load_form p thread profile (memory p) oracle current 30 (inputLoad .b)
    running pc (input_source_fetch .b)
  have newTick := tick_load_form p thread profile larger oracle current 30 (inputLoad .b)
    running pc (input_source_fetch .b)
  rcases data_load_cases p initial a b pre larger extension current thread oracle .b cell pointer with
    ⟨reason,old,new⟩ | ⟨valueB,answerB,old,new⟩
  · exact loop_tick_result p thread profile oracle larger current _
      (by simpa only [old] using oldTick) (by simpa only [new] using newTick) (LoopPrefix.fault _ reason rfl)
  · let readB := boundedInputAccess p initial a b pre thread oracle h active .b valueB
    let data : IterationData := ⟨valueA,valueB,readA,readB⟩
    have sourceB : oracle ((loopState p thread h.history).query+1)=.scalar (.real .f32 valueB) := by
      simpa only [current,first_read_query] using answerB
    have valid : h.ValidIteration data :=
      ⟨h.valid,active,answerA,sourceB,madeA,actual_input_access p initial a b pre thread oracle h active .b valueB⟩
    exact loop_tick_result p thread profile oracle larger current _
      (by simpa only [old,tailState,tailPrefix,bothReadState,data,readB,current,cell,boundedInputAccess] using oldTick)
      (by simpa only [new,tailState,tailPrefix,bothReadState,data,readB,current,cell,boundedInputAccess] using newTick)
      (LoopPrefix.tail h data valid 0 (by decide))

include pre extension in
theorem finish_store_tick (done : h.history.length=p.k.toNat) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle
      (finishState p thread oracle h 4)) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle (finishState p thread oracle h 4)=
      MachineState.tick program (geometry p) thread profile larger oracle (finishState p thread oracle h 4) := by
  have base := finish_base_metadata p thread oracle h
  have frame := output_prefix_frame (finishState p thread oracle h 0)
    (rowWord p thread) (strideBytes p.n) (colBytes p thread) p.c 4 (by decide)
  have pc : (finishState p thread oracle h 4).pc=40 := by
    calc
      _=(finishState p thread oracle h 0).pc+4 := frame.1
      _=40 := by rw [base.1]
  have running : (finishState p thread oracle h 4).status=.running := frame.2.1.trans base.2
  have result := finish_store_correspondence p initial a b pre thread oracle h larger extension
  have oldTick := tick_store_form p thread profile (memory p) oracle _ 40 outputStore running pc rfl
  have newTick := tick_store_form p thread profile larger oracle _ 40 outputStore running pc rfl
  exact loop_tick_result p thread profile oracle larger _ _
    (by simpa only [result.1] using oldTick) (by simpa only [result.2] using newTick)
    (LoopPrefix.stored h done _ (actual_output_access p initial a b pre thread oracle h))
end Loads

/-- Every classified actual loop state has the same next tick. The original
matrix Pre establishes all original access bounds; no oracle value is fixed. -/
theorem loop_prefix_tick (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (s : MachineState) (known : LoopPrefix p thread oracle s) :
    LoopPrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle s) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle s=
      MachineState.tick program (geometry p) thread profile larger oracle s := by
  cases known with
  | loop h => exact loop_compare_tick p thread profile oracle larger h
  | compared h => exact loop_branch_tick p thread profile oracle larger h
  | guarded h =>
      by_cases active : h.history.length<p.k.toNat
      · exact active_read_a_tick p initial a b pre thread profile oracle larger extension h active
      · have last : h.history.length=p.k.toNat := by have bound := h.bound;omega
        have current : guardState p thread oracle h=finishState p thread oracle h 0 := by
          simp only [guardState,finishState,outputPrefix,last]
        rw [current]
        exact output_scalar_tick p thread profile oracle larger h last 0 (by decide)
  | readA h active value access answer made =>
      exact active_read_b_tick p initial a b pre thread profile oracle larger extension h active value access answer made
  | tail h data valid count bound => exact tail_tick p thread profile oracle larger h data valid count bound
  | output h done count bound =>
      by_cases small : count<4
      · exact output_scalar_tick p thread profile oracle larger h done count small
      · have last : count=4 := by omega
        subst count
        exact finish_store_tick p initial a b pre thread profile oracle larger extension h done
  | stored h done write made => exact stored_exit_tick p thread profile oracle larger h write
  | exited _ stopped =>
      have old := MachineState.tick_exited program (geometry p) thread profile (memory p) oracle s stopped
      have new := MachineState.tick_exited program (geometry p) thread profile larger oracle s stopped
      exact loop_tick_result p thread profile oracle larger s s old new (LoopPrefix.exited s stopped)
  | fault _ reason stopped =>
      have old := MachineState.tick_fault program (geometry p) thread profile (memory p) oracle s reason stopped
      have new := MachineState.tick_fault program (geometry p) thread profile larger oracle s reason stopped
      exact loop_tick_result p thread profile oracle larger s s old new (LoopPrefix.fault s reason stopped)

#print axioms active_read_a_tick
#print axioms active_read_b_tick
#print axioms finish_store_tick
#print axioms loop_prefix_tick
end
end ScalarMatmul.NativeFrame
