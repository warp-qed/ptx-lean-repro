import Kernels.SimpleMegakernel.NativeRunFrameStates
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

private theorem tick_step (s : MachineState) (t : Tid) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (index : Nat) (instruction : Instruction)
    (running : s.status=.running) (pc : s.pc=index) (found : program[index]?=some instruction) :
    MachineState.tick program geometry (coord t) profile environment oracle s =
      s.step geometry (coord t) profile environment oracle instruction := by
  subst index
  simp only [MachineState.tick,running,found]

/-- Every actual reachable prefix has the same next state. The branch
classification covers arbitrary tickets,including no-job paths,and faults. -/
theorem prefix_tick (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (t : Tid) (profile : MachineProfile) (oracle : Oracle) (s : MachineState)
    (known : Prefix p pre.noWrap t s) :
    Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle s) ∧
      MachineState.tick program geometry (coord t) profile (memory p) oracle s =
        MachineState.tick program geometry (coord t) profile larger oracle s := by
  have loadCase (current next : MachineState) (index : Nat) (load : ScalarLoad)
      (running : current.status=.running) (pc : current.pc=index)
      (found : program[index]?=some ⟨none,.load load⟩)
      (result : current.evalLoad geometry (coord t) (memory p) oracle load=.ok next)
      (nextKnown : Prefix p pre.noWrap t next) :
      Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle current) ∧
        MachineState.tick program geometry (coord t) profile (memory p) oracle current =
          MachineState.tick program geometry (coord t) profile larger oracle current := by
    rw [tick_step current t profile (memory p) oracle index _ running pc found,
      tick_step current t profile larger oracle index _ running pc found]
    simp only [MachineState.step,running,MachineState.evalOpcode,result,
      extension.evalLoad current next geometry (coord t) oracle load result]
    exact ⟨nextKnown,True.intro⟩
  have scalarCase (current next : MachineState) (index : Nat) (guard : Option PredicateOperand) (opcode : ScalarOpcode)
      (running : current.status=.running) (pc : current.pc=index)
      (found : program[index]?=some ⟨guard,.scalar opcode⟩)
      (result : current.step geometry (coord t) profile (memory p) oracle ⟨guard,.scalar opcode⟩=next)
      (nextKnown : Prefix p pre.noWrap t next) :
      Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle current) ∧
        MachineState.tick program geometry (coord t) profile (memory p) oracle current =
          MachineState.tick program geometry (coord t) profile larger oracle current := by
    rw [tick_step current t profile (memory p) oracle index _ running pc found,
      tick_step current t profile larger oracle index _ running pc found]
    constructor
    · rw [result];exact nextKnown
    · rfl
  have storeCase (current next : MachineState) (index : Nat) (store : ScalarStore)
      (running : current.status=.running) (pc : current.pc=index)
      (found : program[index]?=some ⟨none,.store store⟩)
      (result : current.evalStore geometry (coord t) (memory p) store=.ok next)
      (nextKnown : Prefix p pre.noWrap t next) :
      Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle current) ∧
        MachineState.tick program geometry (coord t) profile (memory p) oracle current =
          MachineState.tick program geometry (coord t) profile larger oracle current := by
    rw [tick_step current t profile (memory p) oracle index _ running pc found,
      tick_step current t profile larger oracle index _ running pc found]
    simp only [MachineState.step,running,MachineState.evalOpcode,result,
      extension.evalStore current next geometry (coord t) store result]
    exact ⟨nextKnown,True.intro⟩
  cases known with
  | initial =>
      exact loadCase (state t) _ 0 (parameterLoad 0 3) rfl rfl rfl
        (actual_parameter_load p (state t) t 0 3 _ oracle rfl) Prefix.paramA
  | paramA =>
      exact loadCase (afterA t (pointerA p)) _ 1 (parameterLoad 1 4) rfl rfl rfl
        (actual_parameter_load p (afterA t (pointerA p)) t 1 4 _ oracle rfl) Prefix.paramB
  | paramB =>
      exact loadCase (afterB t (pointerA p) (pointerB p)) _ 2 (parameterLoad 2 5) rfl rfl rfl
        (actual_parameter_load p (afterB t (pointerA p) (pointerB p)) t 2 5 _ oracle rfl) Prefix.paramC
  | paramC =>
      let current := afterC t (pointerA p) (pointerB p) (pointerC p)
      have reduced (environment : MemoryEnvironment) :
          MachineState.tick program geometry (coord t) profile environment oracle current =
            match current.evalAtomic geometry (coord t) environment oracle atomicAdd with
            | .ok next=>next | .error reason=>{current with status:=.fault reason} := by
        rw [tick_step current t profile environment oracle 3 _ rfl rfl rfl]
        simp only [MachineState.step,MachineState.evalOpcode]
        rfl
      rcases atomic_cases p initial pre larger extension current t oracle
          (atomic_pointer t (pointerA p) (pointerB p) (pointerC p)) with
        ⟨reason,old,new⟩ | ⟨ticket,old,new⟩
      · rw [reduced (memory p),reduced larger,old,new]
        exact ⟨Prefix.fault _ reason rfl,rfl⟩
      · rw [reduced (memory p),reduced larger,old,new]
        exact ⟨Prefix.atomic ticket,rfl⟩
  | atomic ticket =>
      exact scalarCase (atomicState p pre.noWrap t ticket) _ 4 none
        (.compare .eq (.unsigned .w32) 6 none (.register 0) (.immediate (.bits 32 0)) none)
        rfl rfl rfl rfl (Prefix.zeroTest ticket)
  | zeroTest ticket =>
      by_cases zero : ticket=0
      · subst ticket
        exact scalarCase (zeroTestState p pre.noWrap t 0) _ 5 (some ⟨6,false⟩) (.branch 9)
          rfl rfl rfl rfl Prefix.zeroTaken
      · exact scalarCase (zeroTestState p pre.noWrap t ticket) _ 5 (some ⟨6,false⟩) (.branch 9)
          rfl rfl rfl (zero_branch_fallthrough p profile t oracle _ _ _ ticket _ _ zero)
          (Prefix.zeroFall ticket zero)
  | zeroTaken =>
      exact scalarCase _ _ 9 none (.move (.unsigned .w32) 1 (.immediate (.bits 32 1)))
        rfl rfl rfl rfl Prefix.jobX
  | jobX =>
      have pointer : (beforeX p pre.noWrap t).memoryPointer geometry (coord t) (jobStore 1 4).address=
          .ok (pointerB p) := by
        change Except.ok ((pointerB p).setWidth 64+0)=_
        simp
      exact storeCase (beforeX p pre.noWrap t) _ 10 (jobStore 1 4) rfl rfl rfl
        (actual_store p _ t 1 4 _ 1 _ pointer rfl (cell_access_valid p initial pre .x t 1)) Prefix.outputX
  | outputX =>
      exact scalarCase _ _ 11 none (.branch 14) rfl rfl rfl rfl Prefix.jumpX
  | jumpX =>
      exact scalarCase _ _ 14 none .exit rfl rfl rfl rfl (Prefix.exited _ rfl)
  | zeroFall ticket nonzero =>
      exact scalarCase (zeroFallState p pre.noWrap t ticket) _ 6 none
        (.compare .eq (.unsigned .w32) 7 none (.register 0) (.immediate (.bits 32 1)) none)
        rfl rfl rfl rfl (Prefix.oneTest ticket nonzero)
  | oneTest ticket nonzero =>
      by_cases one : ticket=1
      · subst ticket
        exact scalarCase (oneTestState p pre.noWrap t 1) _ 7 (some ⟨7,false⟩) (.branch 12)
          rfl rfl rfl rfl Prefix.oneTaken
      · exact scalarCase (oneTestState p pre.noWrap t ticket) _ 7 (some ⟨7,false⟩) (.branch 12)
          rfl rfl rfl (one_branch_fallthrough p profile t oracle _ _ _ ticket _ _ one)
          (Prefix.oneFall ticket nonzero one)
  | oneTaken =>
      exact scalarCase _ _ 12 none (.move (.unsigned .w32) 2 (.immediate (.bits 32 2)))
        rfl rfl rfl rfl Prefix.jobY
  | jobY =>
      have pointer : (beforeY p pre.noWrap t).memoryPointer geometry (coord t) (jobStore 2 5).address=
          .ok (pointerC p) := by
        change Except.ok ((pointerC p).setWidth 64+0)=_
        simp
      exact storeCase (beforeY p pre.noWrap t) _ 13 (jobStore 2 5) rfl rfl rfl
        (actual_store p _ t 2 5 _ 2 _ pointer rfl (cell_access_valid p initial pre .y t 2)) Prefix.outputY
  | outputY =>
      exact scalarCase _ _ 14 none .exit rfl rfl rfl rfl (Prefix.exited _ rfl)
  | oneFall ticket nonzero notOne =>
      exact scalarCase _ _ 8 none (.branch 14) rfl rfl rfl rfl (Prefix.noJob ticket nonzero notOne)
  | noJob ticket nonzero notOne =>
      exact scalarCase _ _ 14 none .exit rfl rfl rfl rfl (Prefix.exited _ rfl)
  | exited current stopped =>
      rw [MachineState.tick_exited _ _ _ _ (memory p) _ _ stopped,
        MachineState.tick_exited _ _ _ _ larger _ _ stopped]
      exact ⟨Prefix.exited _ stopped,rfl⟩
  | fault current reason stopped =>
      rw [MachineState.tick_fault _ _ _ _ (memory p) _ _ reason stopped,
        MachineState.tick_fault _ _ _ _ larger _ _ reason stopped]
      exact ⟨Prefix.fault _ reason stopped,rfl⟩

/-- Equality of ENTIRE actual MachineState for every Oracle and finite count,
including erroneous Oracle answers and no-job branch outcomes. -/
theorem run_eq (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (t : Tid) (profile : MachineProfile) (oracle : Oracle) (steps : Nat) :
    MachineState.run program geometry (coord t) profile (memory p) oracle steps =
      MachineState.run program geometry (coord t) profile larger oracle steps := by
  have preserved : ∀ steps,
      Prefix p pre.noWrap t (MachineState.run program geometry (coord t) profile (memory p) oracle steps) ∧
      MachineState.run program geometry (coord t) profile (memory p) oracle steps =
        MachineState.run program geometry (coord t) profile larger oracle steps := by
    intro steps
    induction steps with
    | zero => exact ⟨Prefix.initial,rfl⟩
    | succ steps ih =>
      change Prefix p pre.noWrap t (MachineState.tick program geometry (coord t) profile (memory p) oracle
        (MachineState.run program geometry (coord t) profile (memory p) oracle steps)) ∧ _
      have transition := prefix_tick p initial pre larger extension t profile oracle _ ih.1
      constructor
      · exact transition.1
      · change MachineState.tick program geometry (coord t) profile (memory p) oracle
          (MachineState.run program geometry (coord t) profile (memory p) oracle steps) =
        MachineState.tick program geometry (coord t) profile larger oracle
          (MachineState.run program geometry (coord t) profile larger oracle steps)
        rw [← ih.2]
        exact transition.2
  exact (preserved steps).2

#print axioms prefix_tick
#print axioms run_eq
end SimpleMegakernel.Unified.NativeFrame
