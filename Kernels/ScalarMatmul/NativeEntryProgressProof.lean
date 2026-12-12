import Kernels.ScalarMatmul.NativeEntryFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem tick_scalar_step_result (p : Params) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (s next : MachineState)
    (environment : MemoryEnvironment) (index : Nat) (guard : Option PredicateOperand) (opcode : ScalarOpcode)
    (running : s.status=.running) (pc : s.pc=index)
    (fetch : program[index]?=some ⟨guard,.scalar opcode⟩)
    (result : s.step (geometry p) thread profile (memory p) oracle ⟨guard,.scalar opcode⟩=next) :
    MachineState.tick program (geometry p) thread profile (memory p) oracle s=next ∧
      MachineState.tick program (geometry p) thread profile environment oracle s=next := by
  have old : MachineState.tick program (geometry p) thread profile (memory p) oracle s=next := by
    simp only [MachineState.tick,running,pc,fetch]
    exact result
  refine ⟨old,?_⟩
  rw [←scalar_tick_environment_eq p thread profile oracle s (memory p) environment guard opcode
    (by simpa only [pc] using fetch)]
  exact old

/-- All original finite entry paths retain the same full next state under
any compatible extension. The only handoff is the actual active loop entry;
row/column-inactive threads instead take their original exit path. -/
theorem entry_prefix_tick (p : Params) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (s : MachineState) (known : EntryPrefix p thread s) :
    (EntryPrefix p thread (MachineState.tick program (geometry p) thread profile (memory p) oracle s) ∨
      ∃ rowActive : rowInactive p thread p.m=false,∃ colActive : colInactive p thread p.n=false,
        MachineState.tick program (geometry p) thread profile (memory p) oracle s=loopEntry p thread) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle s=
      MachineState.tick program (geometry p) thread profile larger oracle s := by
  let entry := entryState p thread
  have entryPC : entry.pc=6 := rfl
  have entryRunning : entry.status=.running := rfl
  have hm : entry.registers 1=some (.bits 32 p.m) := entry_parameter_register p thread 3
  have hn : entry.registers 2=some (.bits 32 p.n) := entry_parameter_register p thread 4
  have hk : entry.registers 3=some (.bits 32 p.k) := entry_parameter_register p thread 5
  have ha : entry.registers 10=some (.bits 64 p.a) := entry_parameter_register p thread 0
  have hb : entry.registers 11=some (.bits 64 p.b) := entry_parameter_register p thread 1
  have finish (current next : MachineState)
      (old : MachineState.tick program (geometry p) thread profile (memory p) oracle current=next)
      (new : MachineState.tick program (geometry p) thread profile larger oracle current=next)
      (nextKnown : EntryPrefix p thread next ∨
        ∃ rowActive : rowInactive p thread p.m=false,∃ colActive : colInactive p thread p.n=false,
          next=loopEntry p thread) :
      (EntryPrefix p thread (MachineState.tick program (geometry p) thread profile (memory p) oracle current) ∨
        ∃ rowActive : rowInactive p thread p.m=false,∃ colActive : colInactive p thread p.n=false,
          MachineState.tick program (geometry p) thread profile (memory p) oracle current=loopEntry p thread) ∧
      MachineState.tick program (geometry p) thread profile (memory p) oracle current=
        MachineState.tick program (geometry p) thread profile larger oracle current := by
    exact ⟨by simpa only [old] using nextKnown,old.trans new.symm⟩
  have coordinateCase (count : Nat) (small : count<8) := by
    let i : Fin 8 := ⟨count,small⟩
    have frame := coordinate_prefix_frame p thread entry count (by omega)
    have pc : (coordinatePrefix p thread entry count).pc=6+count := by omega
    have result := tick_scalar_result p thread profile oracle _ _ larger (6+count) (coordinateOpcode i)
      (frame.2.1.trans entryRunning) pc (coordinate_source_fetch i)
      (actual_coordinate_step p profile thread oracle entry i)
    exact finish _ _ result.1 result.2 (Or.inl (EntryPrefix.coordinates (count+1) (by omega)))
  have initialCase (rowActive : rowInactive p thread p.m=false)
      (colActive : colInactive p thread p.n=false) (count : Nat) (small : count<9) := by
    let i : Fin 9 := ⟨count,small⟩
    have frame := initial_prefix_frame p thread entry p.m p.n p.k p.a p.b count (by omega)
    have dispatchPC : (afterColGuard p thread entry p.m p.n).pc=18 := by
      simp only [afterColGuard,colActive,Bool.false_eq_true,reduceIte,afterColCompare,
        afterRowGuard,rowActive,afterRowCompare,MachineState.write,MachineState.advance]
      rfl
    have dispatchRunning : (afterColGuard p thread entry p.m p.n).status=.running := by
      simp only [afterColGuard,colActive,Bool.false_eq_true,reduceIte,afterColCompare,
        afterRowGuard,rowActive,afterRowCompare,MachineState.write,MachineState.advance]
      rfl
    have pc : (initialPrefix p thread entry p.m p.n p.k p.a p.b count).pc=18+count := by omega
    have result := tick_scalar_result p thread profile oracle _ _ larger (18+count) (initialOpcode i)
      (frame.2.1.trans dispatchRunning) pc (initial_source_fetch i)
      (actual_initial_step p profile thread oracle entry p.m p.n p.k p.a p.b i hn hk ha hb rowActive colActive)
    apply finish _ _ result.1 result.2
    by_cases more : count+1<9
    · exact Or.inl (EntryPrefix.initializing rowActive colActive (count+1) more)
    · have last : count+1=9 := by omega
      exact Or.inr ⟨rowActive,colActive,by rw [last]⟩
  cases known with
  | parameters count bound =>
      by_cases small : count<6
      · let slot : ParameterSlot := ⟨count,small⟩
        let current := parameterPrefix p thread (parameterArguments p) count
        let next := parameterPrefix p thread (parameterArguments p) (count+1)
        have frame := parameter_prefix_frame p thread (parameterArguments p) count bound
        have running : current.status=.running := frame.2.1
        have pc : current.pc=count := frame.1
        have fetch : program[count]?=some ⟨none,.load (parameterLoad slot)⟩ := source_parameter_fetch slot
        have load := actual_parameter_load p thread current slot oracle
        have largerLoad := extension.evalLoad current _ (geometry p) thread oracle (parameterLoad slot) load
        have old : MachineState.tick program (geometry p) thread profile (memory p) oracle current=next := by
          simp only [MachineState.tick,running,pc,fetch,MachineState.step,MachineState.evalOpcode,load]
          simp only [next,parameterPrefix,small,↓reduceDIte]
          rfl
        have new : MachineState.tick program (geometry p) thread profile larger oracle current=next := by
          simp only [MachineState.tick,running,pc,fetch,MachineState.step,MachineState.evalOpcode,largerLoad]
          simp only [next,parameterPrefix,small,↓reduceDIte]
          rfl
        exact finish current next old new (Or.inl (EntryPrefix.parameters (count+1) (by omega)))
      · have last : count=6 := by omega
        subst count
        exact coordinateCase 0 (by decide)
  | coordinates count bound =>
      by_cases small : count<8
      · exact coordinateCase count small
      · have last : count=8 := by omega
        subst count
        have result := tick_scalar_result p thread profile oracle _ _ larger 14
          (.compare .ge (.unsigned .w32) 0 none (.register 8) (.register 1) none)
          rfl rfl rfl (actual_row_compare p profile thread oracle entry p.m hm)
        exact finish _ _ result.1 result.2 (Or.inl EntryPrefix.rowCompared)
  | rowCompared =>
      have result := tick_scalar_step_result p thread profile oracle _ _ larger 15
        (some ⟨0,false⟩) (.branch 41) rfl rfl rfl
        (actual_row_branch p profile thread oracle entry p.m entryRunning)
      exact finish _ _ result.1 result.2 (Or.inl EntryPrefix.rowGuarded)
  | rowGuarded =>
      by_cases rowActive : rowInactive p thread p.m=false
      ·
        have pc : (afterRowGuard p thread entry p.m).pc=16 := by
          simp only [afterRowGuard,rowActive,Bool.false_eq_true,reduceIte];rfl
        have running : (afterRowGuard p thread entry p.m).status=.running := by
          simp only [afterRowGuard,rowActive,Bool.false_eq_true,reduceIte];rfl
        have result := tick_scalar_result p thread profile oracle _ _ larger 16
          (.compare .ge (.unsigned .w32) 0 none (.register 7) (.register 2) none)
          running pc rfl (actual_col_compare p profile thread oracle entry p.m p.n hn rowActive)
        exact finish _ _ result.1 result.2 (Or.inl (EntryPrefix.colCompared rowActive))
      · have rowTrue : rowInactive p thread p.m=true := by
          cases h : rowInactive p thread p.m <;> simp_all
        have pc : (afterRowGuard p thread entry p.m).pc=41 := by simp only [afterRowGuard,rowTrue,ite_true]
        have running : (afterRowGuard p thread entry p.m).status=.running := by
          simp only [afterRowGuard,rowTrue,ite_true];rfl
        have result := tick_scalar_result p thread profile oracle _ (exitResult p thread _) larger 41 .exit
          running pc rfl rfl
        exact finish _ _ result.1 result.2 (Or.inl (EntryPrefix.exited _ rfl))
  | colCompared rowActive =>
      have pc : (afterColCompare p thread entry p.m p.n).pc=17 := by
        simp only [afterColCompare,afterRowGuard,rowActive,Bool.false_eq_true,reduceIte];rfl
      have running : (afterColCompare p thread entry p.m p.n).status=.running := by
        simp only [afterColCompare,afterRowGuard,rowActive,Bool.false_eq_true,reduceIte];rfl
      have result := tick_scalar_step_result p thread profile oracle _ _ larger 17
        (some ⟨0,false⟩) (.branch 41) running pc rfl
        (actual_col_branch p profile thread oracle entry p.m p.n entryRunning rowActive)
      exact finish _ _ result.1 result.2 (Or.inl (EntryPrefix.colGuarded rowActive))
  | colGuarded rowActive =>
      by_cases colActive : colInactive p thread p.n=false
      · exact initialCase rowActive colActive 0 (by decide)
      · have colTrue : colInactive p thread p.n=true := by
          cases h : colInactive p thread p.n <;> simp_all
        have pc : (afterColGuard p thread entry p.m p.n).pc=41 := by simp only [afterColGuard,colTrue,ite_true]
        have running : (afterColGuard p thread entry p.m p.n).status=.running := by
          simp only [afterColGuard,colTrue,ite_true,afterColCompare,afterRowGuard,rowActive,
            Bool.false_eq_true,reduceIte];rfl
        have result := tick_scalar_result p thread profile oracle _ (exitResult p thread _) larger 41 .exit
          running pc rfl rfl
        exact finish _ _ result.1 result.2 (Or.inl (EntryPrefix.exited _ rfl))
  | initializing rowActive colActive count bound => exact initialCase rowActive colActive count bound
  | exited _ stopped =>
      have old := MachineState.tick_exited program (geometry p) thread profile (memory p) oracle s stopped
      have new := MachineState.tick_exited program (geometry p) thread profile larger oracle s stopped
      exact finish s s old new (Or.inl (EntryPrefix.exited s stopped))

#print axioms tick_scalar_step_result
#print axioms entry_prefix_tick
end
end ScalarMatmul.NativeFrame
