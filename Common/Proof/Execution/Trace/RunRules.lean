import Common.PTX.Execution.Unified

namespace PTX.Model.MachineState

/-- A fault in any earlier finite prefix persists, so an exited run cannot
contain such a prefix. No termination assumption is inferred from this fact. -/
theorem exited_run_no_fault_prefix
    (program : List Instruction) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (steps : Nat) (hexit : (run program geometry thread profile environment oracle steps).status=.exited)
    (index : Nat) (hbound : index ≤ steps) (fault : MachineFault) :
    (run program geometry thread profile environment oracle index).status ≠ .fault fault := by
  intro hprefix
  have hfreeze := run_after_fault program geometry thread profile environment oracle
    index (steps-index) fault hprefix
  have hsum : index+(steps-index)=steps := by omega
  rw [hsum] at hfreeze
  have hs := congrArg MachineState.status hfreeze
  rw [hexit,hprefix] at hs
  cases hs

/-- For an actual fetched unconditional instruction in a running prefix,
a future exited run forces successful opcode evaluation. A failed evaluator
would produce an absorbing fault at the next actual prefix. -/
theorem run_unconditional_opcode_success_of_exit
    (program : List Instruction) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (steps index : Nat) (opcode : Opcode)
    (hexit : (run program geometry thread profile environment oracle steps).status=.exited)
    (hbound : index < steps)
    (hrunning : (run program geometry thread profile environment oracle index).status=.running)
    (hfetch : program[(run program geometry thread profile environment oracle index).pc]?=
      some ⟨none,opcode⟩) :
    ∃ next,
      (run program geometry thread profile environment oracle index).evalOpcode
        geometry thread profile environment oracle opcode=.ok next ∧
      run program geometry thread profile environment oracle (index+1)=next := by
  cases he : (run program geometry thread profile environment oracle index).evalOpcode
      geometry thread profile environment oracle opcode with
  | ok next =>
    refine ⟨next,rfl,?_⟩
    change tick program geometry thread profile environment oracle
      (run program geometry thread profile environment oracle index)=next
    simp [tick,hrunning,hfetch,step,he]
  | error fault =>
    have hf : (run program geometry thread profile environment oracle (index+1)).status=.fault fault := by
      change (tick program geometry thread profile environment oracle
        (run program geometry thread profile environment oracle index)).status=_
      simp [tick,hrunning,hfetch,step,he]
    exact False.elim (exited_run_no_fault_prefix program geometry thread profile environment oracle
      steps hexit (index+1) (by omega) fault hf)

/-- An exited finite run that actually executes a load supplies the load's
successful local evaluator. This is the bridge to data-provenance lemmas,
not a premise about its expected return value. -/
theorem run_unconditional_load_success_of_exit
    (program : List Instruction) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle)
    (steps index : Nat) (load : ScalarLoad)
    (hexit : (run program geometry thread profile environment oracle steps).status=.exited)
    (hbound : index < steps)
    (hrunning : (run program geometry thread profile environment oracle index).status=.running)
    (hfetch : program[(run program geometry thread profile environment oracle index).pc]?=
      some ⟨none,.load load⟩) :
    ∃ next,
      (run program geometry thread profile environment oracle index).evalLoad
        geometry thread environment oracle load=.ok next ∧
      run program geometry thread profile environment oracle (index+1)=next := by
  simpa only [evalOpcode] using run_unconditional_opcode_success_of_exit
    program geometry thread profile environment oracle steps index (.load load)
    hexit hbound hrunning hfetch

#print axioms exited_run_no_fault_prefix
#print axioms run_unconditional_opcode_success_of_exit
#print axioms run_unconditional_load_success_of_exit


theorem running_index_before_exit (P : List Instruction) (G : LaunchGeometry)
    (t : ThreadCoord G) (profile : MachineProfile) (memory : MemoryEnvironment)
    (O : Oracle) (steps index : Nat)
    (hexit : (MachineState.run P G t profile memory O steps).status=.exited)
    (hrunning : (MachineState.run P G t profile memory O index).status=.running) : index<steps := by
  by_contra hn
  have hfreeze:=MachineState.run_after_exit P G t profile memory O steps (index-steps) hexit
  have hsum : steps+(index-steps)=index := by omega
  rw [hsum] at hfreeze
  have hstatus:=congrArg MachineState.status hfreeze
  rw [hrunning,hexit] at hstatus
  cases hstatus


theorem run_step_of_eval (P : List Instruction) (G : LaunchGeometry) (t : ThreadCoord G)
    (profile : MachineProfile) (memory : MemoryEnvironment) (O : Oracle) (index : Nat)
    (s next : MachineState) (op : Opcode)
    (hs : MachineState.run P G t profile memory O index=s) (hrunning : s.status=.running)
    (hfetch : P[s.pc]?=some ⟨none,op⟩)
    (heval : s.evalOpcode G t profile memory O op=.ok next) :
    MachineState.run P G t profile memory O (index+1)=next := by
  change MachineState.tick P G t profile memory O (MachineState.run P G t profile memory O index)=_
  simp [hs,MachineState.tick,hrunning,hfetch,MachineState.step,heval]

#print axioms running_index_before_exit
#print axioms run_step_of_eval
end PTX.Model.MachineState
