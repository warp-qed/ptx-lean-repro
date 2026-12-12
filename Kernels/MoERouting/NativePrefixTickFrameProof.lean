import Kernels.MoERouting.NativeRunFrameStates

namespace MoERouting.NativeFrame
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

/-- Every reachable state takes the same actual next tick under an
arbitrary compatible extension, including malformed data Oracle answers. -/
theorem prefix_tick (p : Params) (initial : InitialMemory) (score0 score1 : Fin p.n.toNat → ℝ)
    (pre : Pre p initial score0 score1) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (s : MachineState) (known : Prefix p pre.noWrap pre.indexNoWrap thread s) :
    Prefix p pre.noWrap pre.indexNoWrap thread (MachineState.tick program (geometry p) thread profile (memory p) oracle s) ∧
      MachineState.tick program (geometry p) thread profile (memory p) oracle s=
        MachineState.tick program (geometry p) thread profile larger oracle s := by
  let entry:=entryState p thread
  have scalarCase (current next : MachineState) (index : Nat) (opcode : ScalarOpcode)
      (running : current.status=.running) (pc : current.pc=index)
      (fetch : program[index]?=some ⟨none,.scalar opcode⟩)
      (result : current.evalScalar (geometry p) thread profile oracle opcode=.ok next)
      (nextKnown : Prefix p pre.noWrap pre.indexNoWrap thread next) :
      Prefix p pre.noWrap pre.indexNoWrap thread (MachineState.tick program (geometry p) thread profile (memory p) oracle current) ∧
        MachineState.tick program (geometry p) thread profile (memory p) oracle current=
          MachineState.tick program (geometry p) thread profile larger oracle current:=by
    rw [tick_scalar p thread profile _ oracle current next index opcode running pc fetch result,
      tick_scalar p thread profile larger oracle current next index opcode running pc fetch result]
    exact ⟨nextKnown,rfl⟩
  cases known with
  | parameters count small=>
    by_cases before : count<4
    · let slot : ParameterSlot:=⟨count,before⟩
      let current:=parameterPrefix p thread (parameterArguments p) count
      have frame:=parameter_prefix_frame p thread (parameterArguments p) count small
      have old:=actual_parameter_load p thread current slot oracle
      rw [tick_load p thread profile _ oracle current count (parameterLoad slot) frame.2.1 frame.1 (source_parameter_fetch slot),
        tick_load p thread profile larger oracle current count (parameterLoad slot) frame.2.1 frame.1 (source_parameter_fetch slot),
        old,extension.evalLoad current _ (geometry p) thread oracle (parameterLoad slot) old]
      refine ⟨?_,rfl⟩
      simpa only [parameterPrefix,dif_pos before] using
        (Prefix.parameters (p:=p) (safe:=pre.noWrap) (bound:=pre.indexNoWrap) (thread:=thread) (count+1) (by omega))
    · have equal : count=4:=by omega
      subst count
      exact scalarCase entry _ 4 (.move (.unsigned .w32) 2 (.special .ctaidX)) rfl rfl rfl
        (actual_move_block p profile thread oracle entry) Prefix.block
  | block=>
    exact scalarCase _ _ 5 (.move (.unsigned .w32) 3 (.special .ntidX)) rfl rfl rfl
      (actual_move_block_size p profile thread oracle entry) Prefix.blockSize
  | blockSize=>
    exact scalarCase _ _ 6 (.move (.unsigned .w32) 4 (.special .tidX)) rfl rfl rfl
      (actual_move_local p profile thread oracle entry) Prefix.localIndex
  | localIndex=>
    exact scalarCase _ _ 7 (.integerMad .low false .w32 5 (.register 2) (.register 3) (.register 4)) rfl rfl rfl
      (actual_index_mad p profile thread oracle entry) Prefix.index
  | index=>
    exact scalarCase _ _ 8 (.compare .ge (.unsigned .w32) 0 none (.register 5) (.register 1) none) rfl rfl rfl
      (actual_index_compare p profile thread oracle entry p.n rfl) Prefix.compare
  | compare=>
    have old:=actual_index_branch p profile thread oracle entry p.n rfl
    have same : MachineState.tick program (geometry p) thread profile (memory p) oracle (afterCompare p thread entry p.n)=afterGuard p thread entry p.n:=old
    have extended : MachineState.tick program (geometry p) thread profile larger oracle (afterCompare p thread entry p.n)=afterGuard p thread entry p.n:=by
      change (afterCompare p thread entry p.n).step (geometry p) thread profile larger oracle ⟨some ⟨0,false⟩,.scalar (.branch 19)⟩=_
      exact old
    rw [same,extended]
    exact ⟨Prefix.guard,rfl⟩
  | guard=>
    cases active : inactive p thread p.n with
    | false=>
      let current:=afterGuard p thread entry p.n
      have running : current.status=.running:=by simp [current,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
      have pc : current.pc=10:=by simp [current,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
      exact scalarCase current _ 10 (.product .wide false .w32 10 (.register 5) (.immediate (.bits 32 4))) running pc rfl
        (actual_wide_offset p profile thread oracle entry p.n active) (Prefix.offset active)
    | true=>
      let current:=afterGuard p thread entry p.n
      have running : current.status=.running:=by simp [current,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
      have pc : current.pc=19:=by simp [current,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
      exact scalarCase current (exitResult p thread current) 19 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | offset active=>
    let current:=afterOffset p thread entry p.n
    have running : current.status=.running:=by simp [current,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
    have pc : current.pc=11:=by simp [current,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
    exact scalarCase current _ 11 (.integerBinary .add false .w64 11 (.register 7) (.register 10)) running pc rfl
      (actual_input_pointer p profile thread oracle entry p.n p.score0 rfl) (Prefix.inputPointer active)
  | inputPointer active=>
    let current:=afterInputPointer p thread entry p.n p.score0
    have running : current.status=.running:=by simp [current,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
    have pc : current.pc=12:=by simp [current,afterInputPointer,afterOffset,afterGuard,active,entry,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write];all_goals rfl
    have pointer : current.memoryPointer (geometry p) thread inputLoad.address=.ok (elementAddress p .score0 (index p thread)):=by
      change (Except.ok ((p.score0+BitVec.ofNat 64 ((indexWord p thread).toNat*4))+0) : Except MachineFault (BitVec 64))=_
      have word : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread pre.indexNoWrap
      rw [word]
      simp [elementAddress,Params.pointer,Nat.mul_comm,BitVec.add_zero]
    rw [tick_load p thread profile _ oracle current 12 inputLoad running pc rfl,
      tick_load p thread profile larger oracle current 12 inputLoad running pc rfl]
    rcases first_load_cases p initial score0 score1 pre larger extension current thread oracle active pointer with
      ⟨reason,old,new⟩|⟨value,old,new⟩
    · rw [old,new];exact ⟨Prefix.fault _ reason rfl,rfl⟩
    · rw [old,new];exact ⟨Prefix.first active value,rfl⟩
  | first active left=>
    let current:=firstState p pre.noWrap pre.indexNoWrap thread active left
    have running : current.status=.running:=by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=13:=by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    exact scalarCase current _ 13 (.integerBinary .add false .w64 11 (.register 8) (.register 10)) running pc rfl
      (actual_second_pointer p profile thread oracle current p.score1 (BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        (by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl) (by simp [current,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl)) (Prefix.rightPointer active left)
  | rightPointer active left=>
    let current:=rightPointerState p pre.noWrap pre.indexNoWrap thread active left
    have running : current.status=.running:=by simp [current,firstState,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=14:=by simp [current,firstState,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pointer : current.memoryPointer (geometry p) thread secondLoad.address=.ok (elementAddress p .score1 (index p thread)):=by
      change (Except.ok ((p.score1+BitVec.ofNat 64 ((indexWord p thread).toNat*4))+0) : Except MachineFault (BitVec 64))=_
      have word : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread pre.indexNoWrap
      rw [word]
      simp [elementAddress,Params.pointer,Nat.mul_comm,BitVec.add_zero]
    rw [tick_load p thread profile _ oracle current 14 secondLoad running pc rfl,
      tick_load p thread profile larger oracle current 14 secondLoad running pc rfl]
    rcases second_load_cases p initial score0 score1 pre larger extension current thread oracle active pointer with
      ⟨reason,old,new⟩|⟨value,old,new⟩
    · rw [old,new];exact ⟨Prefix.fault _ reason rfl,rfl⟩
    · rw [old,new];exact ⟨Prefix.both active left value,rfl⟩
  | both active left right=>
    let current:=bothState p pre.noWrap pre.indexNoWrap thread active left right
    have running : current.status=.running:=by simp [current,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=15:=by simp [current,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    exact scalarCase current _ 15 (.compare .ge (.float .f32) 0 none (.register 12) (.register 13) none) running pc rfl
      (compare_actual_registers p thread profile oracle current left right (by simp [current,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl) (by simp [current,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl))
      (Prefix.compared active left right)
  | compared active left right=>
    let current:=MoERouting.compared (bothState p pre.noWrap pre.indexNoWrap thread active left right) left right
    have running : current.status=.running:=by simp [current,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=16:=by simp [current,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    exact scalarCase current _ 16 (.select (.unsigned .w32) 6 (.immediate (.bits 32 0)) (.immediate (.bits 32 1)) ⟨0,false⟩) running pc rfl
      (select_actual_predicate p thread profile oracle (bothState p pre.noWrap pre.indexNoWrap thread active left right) left right)
      (Prefix.selected active left right)
  | selected active left right=>
    let current:=selectedState (bothState p pre.noWrap pre.indexNoWrap thread active left right) left right
    have running : current.status=.running:=by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=17:=by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    exact scalarCase current _ 17 (.integerBinary .add false .w64 11 (.register 9) (.register 10)) running pc rfl
      (actual_route_pointer p profile thread oracle current p.route (BitVec.ofNat 64 ((indexWord p thread).toNat*4))
        (by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl) (by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl)) (Prefix.outputPointer active left right)
  | outputPointer active left right=>
    let current:=resultPointerState p pre.noWrap pre.indexNoWrap thread active left right
    let next:=storedState p pre.noWrap pre.indexNoWrap thread active left right
    have running : current.status=.running:=by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,outputPointer,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=18:=by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,outputPointer,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pointer : current.memoryPointer (geometry p) thread outputStore.address=.ok (elementAddress p .route (index p thread)):=by
      change (Except.ok ((p.route+BitVec.ofNat 64 ((indexWord p thread).toNat*4))+0) : Except MachineFault (BitVec 64))=_
      have word : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread pre.indexNoWrap
      rw [word]
      simp [elementAddress,Params.pointer,Nat.mul_comm,BitVec.add_zero]
    have old : current.evalStore (geometry p) thread (memory p) outputStore=.ok next:=
      actual_output_store p thread current _ (routeWord left right) _ pointer
        (by simp [current,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,outputPointer,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory,PTX.put];all_goals rfl) (buffer_access_valid p initial score0 score1 pre thread .route
          ⟨index p thread,active_index_lt p thread pre.indexNoWrap active⟩ (integerBytes 4 (routeWord left right)))
    rw [tick_store p thread profile _ oracle current 18 outputStore running pc rfl,old,
      tick_store p thread profile larger oracle current 18 outputStore running pc rfl,
      extension.evalStore current next (geometry p) thread outputStore old]
    exact ⟨Prefix.stored active left right,rfl⟩
  | stored active left right=>
    let current:=storedState p pre.noWrap pre.indexNoWrap thread active left right
    have running : current.status=.running:=by simp [current,resultPointerState,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,outputPointer,outputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    have pc : current.pc=19:=by simp [current,resultPointerState,selectedState,MoERouting.compared,bothState,rightPointerState,firstState,secondResult,secondPointer,inputResult,outputPointer,outputResult,afterInputPointer,afterOffset,afterGuard,active,entryState,afterCompare,afterIndex,afterLocal,afterBlockSize,afterBlock,MachineState.advance,MachineState.write,MachineState.emitMemory];all_goals rfl
    exact scalarCase current (exitResult p thread current) 19 .exit running pc rfl rfl (Prefix.exited _ rfl)
  | exited current stopped=>
    rw [MachineState.tick_exited _ _ _ _ _ _ _ stopped,MachineState.tick_exited _ _ _ _ larger _ _ stopped]
    exact ⟨Prefix.exited _ stopped,rfl⟩
  | fault current reason stopped=>
    rw [MachineState.tick_fault _ _ _ _ _ _ _ reason stopped,MachineState.tick_fault _ _ _ _ larger _ _ reason stopped]
    exact ⟨Prefix.fault _ reason stopped,rfl⟩

#print axioms prefix_tick
end
end MoERouting.NativeFrame
