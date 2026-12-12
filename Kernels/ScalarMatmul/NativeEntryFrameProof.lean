import Kernels.ScalarMatmul.NativeRunFrameInvariant

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- The finite source prefix before its loop. These are the original proof's
actual state expressions, not a replacement PTX interpreter. -/
inductive EntryPrefix (p : Params) (thread : ThreadCoord (geometry p)) : MachineState → Prop where
  | parameters (count : Nat) (bound : count≤6) :
      EntryPrefix p thread (parameterPrefix p thread (parameterArguments p) count)
  | coordinates (count : Nat) (bound : count≤8) :
      EntryPrefix p thread (coordinatePrefix p thread (entryState p thread) count)
  | rowCompared : EntryPrefix p thread (afterRowCompare p thread (entryState p thread) p.m)
  | rowGuarded : EntryPrefix p thread (afterRowGuard p thread (entryState p thread) p.m)
  | colCompared (rowActive : rowInactive p thread p.m=false) :
      EntryPrefix p thread (afterColCompare p thread (entryState p thread) p.m p.n)
  | colGuarded (rowActive : rowInactive p thread p.m=false) :
      EntryPrefix p thread (afterColGuard p thread (entryState p thread) p.m p.n)
  | initializing (rowActive : rowInactive p thread p.m=false)
      (colActive : colInactive p thread p.n=false) (count : Nat) (bound : count<9) :
      EntryPrefix p thread (initialPrefix p thread (entryState p thread) p.m p.n p.k p.a p.b count)
  | exited (s : MachineState) (stopped : s.status=.exited) : EntryPrefix p thread s

theorem scalar_step_environment_eq (p : Params) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState)
    (before after : MemoryEnvironment) (guard : Option PredicateOperand) (opcode : ScalarOpcode) :
    s.step (geometry p) thread profile before oracle ⟨guard,.scalar opcode⟩=
      s.step (geometry p) thread profile after oracle ⟨guard,.scalar opcode⟩ :=
  (MachineState.step_scalar s (geometry p) thread profile before oracle ⟨guard,opcode⟩).trans
    (MachineState.step_scalar s (geometry p) thread profile after oracle ⟨guard,opcode⟩).symm

theorem scalar_tick_environment_eq (p : Params) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState)
    (before after : MemoryEnvironment) (guard : Option PredicateOperand) (opcode : ScalarOpcode)
    (fetch : program[s.pc]?=some ⟨guard,.scalar opcode⟩) :
    MachineState.tick program (geometry p) thread profile before oracle s=
      MachineState.tick program (geometry p) thread profile after oracle s := by
  cases status : s.status <;> simp only [MachineState.tick,status,fetch]
  · exact scalar_step_environment_eq p thread profile oracle s before after guard opcode
  all_goals rfl

theorem tick_scalar_result (p : Params) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (s next : MachineState)
    (environment : MemoryEnvironment) (index : Nat) (opcode : ScalarOpcode)
    (running : s.status=.running) (pc : s.pc=index)
    (fetch : program[index]?=some ⟨none,.scalar opcode⟩)
    (result : s.evalOpcode (geometry p) thread profile (memory p) oracle (.scalar opcode)=.ok next) :
    MachineState.tick program (geometry p) thread profile (memory p) oracle s=next ∧
      MachineState.tick program (geometry p) thread profile environment oracle s=next := by
  have old : MachineState.tick program (geometry p) thread profile (memory p) oracle s=next := by
    simp only [MachineState.tick,running,pc,fetch,MachineState.step,result]
  refine ⟨old,?_⟩
  rw [←scalar_tick_environment_eq p thread profile oracle s (memory p) environment none opcode
    (by simpa only [pc] using fetch)]
  exact old

theorem entry_parameter_register (p : Params) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (entryState p thread).registers (slotDst slot)=some (parameterArguments p slot).value :=
  parameter_prefix_register p thread (parameterArguments p) slot

theorem empty_active_history (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle)
    (rowActive : rowInactive p thread p.m=false) (colActive : colInactive p thread p.n=false) :
    ∃ h : ActiveHistory p thread oracle,h.history=[] ∧ loopState p thread h.history=loopEntry p thread :=
  ⟨⟨rowActive,colActive,[],True.intro,by simp⟩,rfl,rfl⟩

#print axioms scalar_step_environment_eq
#print axioms scalar_tick_environment_eq
#print axioms tick_scalar_result
#print axioms entry_parameter_register
#print axioms empty_active_history
end
end ScalarMatmul.NativeFrame
