import Kernels.Elementwise.NativeRunFrameStates

namespace Elementwise.NativeFrame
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

/-- Every reachable state has the SAME actual next tick under an arbitrary
compatible extension. The invariant is proved, not supplied as a Kernel Pre. -/
theorem prefix_tick (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (s : MachineState) (known : Prefix p pre.noWrap pre.indexNoWrap thread alpha beta s) :
    Prefix p pre.noWrap pre.indexNoWrap thread alpha beta
        (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle s) ∧
      MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle s=
        MachineState.tick program (geometry p) thread profile larger oracle s := by
  let entry := entryState p thread alpha beta
  have scalarCase (current next : MachineState) (index : Nat) (opcode : ScalarOpcode)
      (running : current.status=.running) (pc : current.pc=index)
      (fetch : program[index]?=some ⟨none,.scalar opcode⟩)
      (result : current.evalScalar (geometry p) thread profile oracle opcode=.ok next)
      (nextKnown : Prefix p pre.noWrap pre.indexNoWrap thread alpha beta next) :
      Prefix p pre.noWrap pre.indexNoWrap thread alpha beta
          (MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle current) ∧
        MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle current=
          MachineState.tick program (geometry p) thread profile larger oracle current := by
    rw [tick_scalar p thread profile _ oracle current next index opcode running pc fetch result,
      tick_scalar p thread profile larger oracle current next index opcode running pc fetch result]
    exact ⟨nextKnown,rfl⟩
  cases known with
  | parameters count small =>
      by_cases before : count<5
      · let slot : ParameterSlot := ⟨count,before⟩
        let arg := parameterArguments p alpha beta slot
        let current := parameterPrefix p thread (parameterArguments p alpha beta) count
        have frame := parameter_prefix_frame p thread (parameterArguments p alpha beta) count small
        have source := pre_argument_source p initial xs alpha beta pre slot
        have old := actual_parameter_load (initial:=initial) p thread current slot arg.value arg.encoded arg.size
          arg.typed arg.encoding oracle source
        rw [tick_load p thread profile _ oracle current count (parameterLoad slot) frame.2.1 frame.1
            (source_parameter_fetch slot),
          tick_load p thread profile larger oracle current count (parameterLoad slot) frame.2.1 frame.1
            (source_parameter_fetch slot),old,extension.evalLoad current _ (geometry p) thread oracle (parameterLoad slot) old]
        refine ⟨?_,rfl⟩
        simpa only [parameterPrefix,dif_pos before] using
          (Prefix.parameters (p:=p) (safe:=pre.noWrap) (bound:=pre.indexNoWrap)
            (thread:=thread) (alpha:=alpha) (beta:=beta) (count+1) (by omega))
      · have equal : count=5 := by omega
        subst count
        exact scalarCase entry _ 5 (.move (.unsigned .w32) 2 (.special .ctaidX)) rfl rfl rfl
          (actual_move_block (initial:=initial) p profile thread oracle entry) Prefix.block
  | block =>
      exact scalarCase _ _ 6 (.move (.unsigned .w32) 3 (.special .ntidX)) rfl rfl rfl
        (actual_move_block_size (initial:=initial) p profile thread oracle entry) Prefix.blockSize
  | blockSize =>
      exact scalarCase _ _ 7 (.move (.unsigned .w32) 4 (.special .tidX)) rfl rfl rfl
        (actual_move_local (initial:=initial) p profile thread oracle entry) Prefix.localIndex
  | localIndex =>
      exact scalarCase _ _ 8 (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4)) rfl rfl rfl
        (actual_index_mad (initial:=initial) p profile thread oracle entry) Prefix.index
  | index =>
      exact scalarCase _ _ 9 (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none)
        rfl rfl rfl (actual_index_compare (initial:=initial) p profile thread oracle entry p.n rfl) Prefix.compare
  | compare =>
      have old := actual_index_branch (initial:=initial) p profile thread oracle entry p.n rfl
      have same : MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle
          (afterCompare p thread entry p.n)=afterGuard p thread entry p.n := old
      have extended : MachineState.tick program (geometry p) thread profile larger oracle
          (afterCompare p thread entry p.n)=afterGuard p thread entry p.n := by
        change (afterCompare p thread entry p.n).step (geometry p) thread profile larger oracle
          ⟨some ⟨0,false⟩,.scalar (.branch 17)⟩=_
        exact old
      rw [same,extended]
      exact ⟨Prefix.guard,rfl⟩
  | guard =>
      cases active : inactive p thread p.n with
      | false =>
          have running : (afterGuard p thread entry p.n).status=.running := by simp [afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
          have pc : (afterGuard p thread entry p.n).pc=11 := by simp [afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
          exact scalarCase _ _ 11 (.product .wide false .w32 8 (.register 5) (.immediate (.bits 32 4)))
            running pc rfl (actual_wide_offset (initial:=initial) p profile thread oracle entry p.n active) (Prefix.offset active)
      | true =>
          have running : (afterGuard p thread entry p.n).status=.running := by simp [afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
          have pc : (afterGuard p thread entry p.n).pc=17 := by simp [afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
          exact scalarCase _ (exitResult p thread (afterGuard p thread entry p.n)) 17 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | offset active =>
      have running : (afterOffset p thread entry p.n).status=.running := by simp [afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
      have pc : (afterOffset p thread entry p.n).pc=12 := by simp [afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
      exact scalarCase _ _ 12 (.integerBinary .add false .w64 9 (.register 6) (.register 8)) running pc rfl
        (actual_input_pointer (initial:=initial) p profile thread oracle entry p.n p.x rfl) (Prefix.inputPointer active)
  | inputPointer active =>
      let current := afterInputPointer p thread entry p.n p.x
      have pointer : current.memoryPointer (geometry p) thread inputLoad.address=.ok (elementAddress p .x (index p thread)) := by
        change (Except.ok ((p.x+BitVec.ofNat 64 ((indexWord p thread).toNat*4))+0) : Except MachineFault (BitVec 64))=_
        have word : (indexWord p thread).toNat=index p thread := index_word_no_wrap p thread pre.indexNoWrap
        rw [word]
        simp [elementAddress,Params.pointer,Nat.mul_comm,BitVec.add_zero]
      have running : current.status=.running := by simp [current,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
      have pc : current.pc=13 := by simp [current,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write]; all_goals rfl
      rw [tick_load p thread profile _ oracle current 13 inputLoad running pc rfl,
        tick_load p thread profile larger oracle current 13 inputLoad running pc rfl]
      rcases data_load_cases p initial xs alpha beta pre larger extension current thread oracle active pointer with
        ⟨reason,old,new⟩ | ⟨value,old,new⟩
      · rw [old,new]
        exact ⟨Prefix.fault _ reason rfl,rfl⟩
      · rw [old,new]
        exact ⟨Prefix.input active value,rfl⟩
  | input active value =>
      let current := inputResult p thread (afterInputPointer p thread entry p.n p.x) value
        (activeInput p pre.noWrap pre.indexNoWrap thread active value)
      have running : current.status=.running := by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      have pc : current.pc=14 := by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      exact scalarCase current _ 14 (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 14 (.register 11) (.register 13) (.register 12))
        running pc rfl (actual_affine_fma (initial:=initial) p profile thread oracle current alpha value beta (by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put]; all_goals rfl) rfl (by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put]; all_goals rfl)) (Prefix.fma active value)
  | fma active value =>
      let current := afterFma p thread entry p.n p.x alpha value beta
        (activeInput p pre.noWrap pre.indexNoWrap thread active value)
      have running : current.status=.running := by simp [current,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      have pc : current.pc=15 := by simp [current,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      exact scalarCase current _ 15 (.integerBinary .add false .w64 10 (.register 7) (.register 8)) running pc rfl
        (actual_output_pointer (initial:=initial) p profile thread oracle entry p.n p.x p.y alpha value beta _ rfl) (Prefix.outputPointer active value)
  | outputPointer active value =>
      let current := afterOutputPointer p thread entry p.n p.x p.y alpha value beta
        (activeInput p pre.noWrap pre.indexNoWrap thread active value)
      let next := outputResult p thread current (activeOutput p pre.noWrap pre.indexNoWrap thread active (alpha*value+beta))
      have running : current.status=.running := by simp [current,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      have pc : current.pc=16 := by simp [current,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      have pointer : current.memoryPointer (geometry p) thread outputStore.address=.ok (elementAddress p .y (index p thread)) := by
        change (Except.ok ((p.y+BitVec.ofNat 64 ((indexWord p thread).toNat*4))+0) : Except MachineFault (BitVec 64))=_
        have word : (indexWord p thread).toNat=index p thread := index_word_no_wrap p thread pre.indexNoWrap
        rw [word]
        simp [elementAddress,Params.pointer,Nat.mul_comm,BitVec.add_zero]
      have old : current.evalStore (geometry p) thread (memory (initial:=initial) p) outputStore=.ok next :=
        actual_output_store (initial:=initial) p thread current _ (alpha*value+beta) _ pointer rfl
          (buffer_access_valid p initial xs alpha beta pre thread .y
            ⟨index p thread,active_index_lt p thread pre.indexNoWrap active⟩ (alpha*value+beta))
      have first : MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle current=next := by
        rw [tick_store p thread profile _ oracle current 16 outputStore running pc rfl,old]
      have last : MachineState.tick program (geometry p) thread profile larger oracle current=next := by
        rw [tick_store p thread profile larger oracle current 16 outputStore running pc rfl,
          extension.evalStore current next (geometry p) thread outputStore old]
      rw [first,last]
      exact ⟨Prefix.stored active value,rfl⟩
  | stored active value =>
      let current := outputResult p thread
        (afterOutputPointer p thread entry p.n p.x p.y alpha value beta
          (activeInput p pre.noWrap pre.indexNoWrap thread active value))
        (activeOutput p pre.noWrap pre.indexNoWrap thread active (alpha*value+beta))
      have running : current.status=.running := by simp [current,outputResult,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      have pc : current.pc=17 := by simp [current,outputResult,afterOutputPointer,afterFma,inputResult,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory]; all_goals rfl
      exact scalarCase current (exitResult p thread current) 17 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | exited current stopped =>
      rw [MachineState.tick_exited _ _ _ _ _ _ _ stopped,MachineState.tick_exited _ _ _ _ larger _ _ stopped]
      exact ⟨Prefix.exited _ stopped,rfl⟩
  | fault current reason stopped =>
      rw [MachineState.tick_fault _ _ _ _ _ _ _ reason stopped,MachineState.tick_fault _ _ _ _ larger _ _ reason stopped]
      exact ⟨Prefix.fault _ _ stopped,rfl⟩

/-- Arbitrary Oracle, every finite step count, and all original launch inputs.
No correctness/Complete premise or expected read answer is needed. -/
theorem run_eq (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle) (steps : Nat) :
    runState (initial:=initial) p profile thread oracle steps=
      MachineState.run program (geometry p) thread profile larger oracle steps := by
  have preserved : ∀ steps,Prefix p pre.noWrap pre.indexNoWrap thread alpha beta
      (runState (initial:=initial) p profile thread oracle steps) ∧
      runState (initial:=initial) p profile thread oracle steps=
        MachineState.run program (geometry p) thread profile larger oracle steps := by
    intro steps
    induction steps with
    | zero => exact ⟨Prefix.parameters 0 (by omega),rfl⟩
    | succ steps ih =>
        have next := prefix_tick p initial xs alpha beta pre larger extension thread profile oracle _ ih.1
        refine ⟨next.1,?_⟩
        change MachineState.tick program (geometry p) thread profile (memory (initial:=initial) p) oracle _=
          MachineState.tick program (geometry p) thread profile larger oracle _
        rw [← ih.2]
        exact next.2
  exact (preserved steps).2

#print axioms prefix_tick
#print axioms run_eq
end
end Elementwise.NativeFrame
