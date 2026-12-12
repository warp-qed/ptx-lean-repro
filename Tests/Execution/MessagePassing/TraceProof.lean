import Tests.Execution.MessagePassing.MemorySteps
import Common.Proof.Execution.Trace.RunRules

namespace PTX.Model.Tests.MessagePassing
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def prefix3 (index : Fin 2) : MachineState :=
  let state := ((MachineState.initial geometry (coord index)).advance.write 0
    (.bits 32 (BitVec.ofNat 32 index.val))).advance.write 3 (.predicate (index.val == 0))
  if index.val = 0 then {state.advance with pc := 6} else state.advance

def writer4 := (prefix3 0).advance.write 1 (.bits 32 42)
def writer5 := writeNext writer4 0 42
def writer6 := writer5.advance.write 1 (.bits 32 1)
def writer7 := writeNext writer6 1 1

def reader4 (flag : BitVec 32) := readNext (prefix3 1) 1 flag
def reader5 (flag data : BitVec 32) := readNext (reader4 flag) 0 data

def exitState (index : Fin 2) (state : MachineState) : MachineState :=
  {state.advance with
    status := .exited
    events := state.events ++ [⟨.program ⟨thread index,state.instruction,0,0⟩,.threadExit⟩]}

theorem run_three (index : Fin 2) (oracle : Oracle) :
    MachineState.run program geometry (coord index) profile memory oracle 3 = prefix3 index := by
  fin_cases index <;> rfl

theorem writer_four (oracle : Oracle) :
    MachineState.run program geometry (coord 0) profile memory oracle 4 = writer4 := by
  change MachineState.tick program geometry (coord 0) profile memory oracle
    (MachineState.run program geometry (coord 0) profile memory oracle 3) = _
  rw [run_three]
  rfl

theorem writer_five (oracle : Oracle) :
    MachineState.run program geometry (coord 0) profile memory oracle 5 = writer5 := by
  exact MachineState.run_step_of_eval program geometry (coord 0) profile memory oracle 4
    writer4 writer5 (.store (storeInstruction 0)) (writer_four oracle) rfl rfl
    (actual_store writer4 0 42 rfl)

theorem writer_six (oracle : Oracle) :
    MachineState.run program geometry (coord 0) profile memory oracle 6 = writer6 := by
  change MachineState.tick program geometry (coord 0) profile memory oracle
    (MachineState.run program geometry (coord 0) profile memory oracle 5) = _
  rw [writer_five]
  rfl

theorem writer_seven (oracle : Oracle) :
    MachineState.run program geometry (coord 0) profile memory oracle 7 = writer7 := by
  exact MachineState.run_step_of_eval program geometry (coord 0) profile memory oracle 6
    writer6 writer7 (.store (storeInstruction 1)) (writer_six oracle) rfl rfl
    (actual_store writer6 1 1 rfl)

theorem writer_eight (oracle : Oracle) :
    MachineState.run program geometry (coord 0) profile memory oracle 8 = exitState 0 writer7 := by
  change MachineState.tick program geometry (coord 0) profile memory oracle
    (MachineState.run program geometry (coord 0) profile memory oracle 7) = _
  rw [writer_seven]
  rfl

theorem reader_four (oracle : Oracle) (flag : BitVec 32)
    (answer : oracle 0 = .scalar (.bits 32 flag)) :
    MachineState.run program geometry (coord 1) profile memory oracle 4 = reader4 flag := by
  exact MachineState.run_step_of_eval program geometry (coord 1) profile memory oracle 3
    (prefix3 1) (reader4 flag) (.load (loadInstruction 1)) (run_three 1 oracle) rfl rfl
    (actual_load (prefix3 1) oracle 1 flag answer)

theorem reader_five (oracle : Oracle) (flag data : BitVec 32)
    (answer0 : oracle 0 = .scalar (.bits 32 flag))
    (answer1 : oracle 1 = .scalar (.bits 32 data)) :
    MachineState.run program geometry (coord 1) profile memory oracle 5 = reader5 flag data := by
  exact MachineState.run_step_of_eval program geometry (coord 1) profile memory oracle 4
    (reader4 flag) (reader5 flag data) (.load (loadInstruction 0))
    (reader_four oracle flag answer0) rfl rfl (actual_load (reader4 flag) oracle 0 data answer1)

theorem reader_six (oracle : Oracle) (flag data : BitVec 32)
    (answer0 : oracle 0 = .scalar (.bits 32 flag))
    (answer1 : oracle 1 = .scalar (.bits 32 data)) :
    MachineState.run program geometry (coord 1) profile memory oracle 6 = exitState 1 (reader5 flag data) := by
  change MachineState.tick program geometry (coord 1) profile memory oracle
    (MachineState.run program geometry (coord 1) profile memory oracle 5) = _
  rw [reader_five oracle flag data answer0 answer1]
  rfl

/-- Complete is used only to recover actual successful loads and finite
prefixes. The two values remain arbitrary here; Consistent is not assumed. -/
theorem complete_reader_source (oracle : Oracle) (steps : Nat)
    (complete : (MachineState.run program geometry (coord 1) profile memory oracle steps).status = .exited) :
    ∃ flag data : BitVec 32,
      oracle 0 = .scalar (.bits 32 flag) ∧ oracle 1 = .scalar (.bits 32 data) ∧
      MachineState.run program geometry (coord 1) profile memory oracle steps =
        exitState 1 (reader5 flag data) := by
  have running3 : (MachineState.run program geometry (coord 1) profile memory oracle 3).status = .running := by
    rw [run_three]; rfl
  have before3 := MachineState.running_index_before_exit program geometry (coord 1) profile memory oracle
    steps 3 complete running3
  obtain ⟨next4, load4, prefix4⟩ := MachineState.run_unconditional_load_success_of_exit
    program geometry (coord 1) profile memory oracle steps 3 (loadInstruction 1)
    complete before3 running3 (by rw [run_three]; rfl)
  rw [run_three] at load4
  obtain ⟨flag, answer0, same4⟩ := load_success_source (prefix3 1) next4 oracle 1 load4
  have four : MachineState.run program geometry (coord 1) profile memory oracle 4 = reader4 flag :=
    prefix4.trans same4
  have running4 : (MachineState.run program geometry (coord 1) profile memory oracle 4).status = .running := by
    rw [four]; rfl
  have before4 := MachineState.running_index_before_exit program geometry (coord 1) profile memory oracle
    steps 4 complete running4
  obtain ⟨next5, load5, prefix5⟩ := MachineState.run_unconditional_load_success_of_exit
    program geometry (coord 1) profile memory oracle steps 4 (loadInstruction 0)
    complete before4 running4 (by rw [four]; rfl)
  rw [four] at load5
  obtain ⟨data, answer1, same5⟩ := load_success_source (reader4 flag) next5 oracle 0 load5
  have five : MachineState.run program geometry (coord 1) profile memory oracle 5 = reader5 flag data :=
    prefix5.trans same5
  have running5 : (MachineState.run program geometry (coord 1) profile memory oracle 5).status = .running := by
    rw [five]; rfl
  have before5 := MachineState.running_index_before_exit program geometry (coord 1) profile memory oracle
    steps 5 complete running5
  have six := reader_six oracle flag data answer0 answer1
  have exited : (MachineState.run program geometry (coord 1) profile memory oracle 6).status = .exited := by
    rw [six]; rfl
  have stable := MachineState.run_after_exit program geometry (coord 1) profile memory oracle 6 (steps-6) exited
  have add : 6+(steps-6) = steps := by omega
  rw [add, six] at stable
  exact ⟨flag, data, answer0, answer1, stable⟩

theorem complete_writer_source (oracle : Oracle) (steps : Nat)
    (complete : (MachineState.run program geometry (coord 0) profile memory oracle steps).status = .exited) :
    MachineState.run program geometry (coord 0) profile memory oracle steps = exitState 0 writer7 := by
  have running : (MachineState.run program geometry (coord 0) profile memory oracle 7).status = .running := by
    rw [writer_seven]; rfl
  have before := MachineState.running_index_before_exit program geometry (coord 0) profile memory oracle
    steps 7 complete running
  have eight := writer_eight oracle
  have exited : (MachineState.run program geometry (coord 0) profile memory oracle 8).status = .exited := by
    rw [eight]; rfl
  have stable := MachineState.run_after_exit program geometry (coord 0) profile memory oracle 8 (steps-8) exited
  have add : 8+(steps-8) = steps := by omega
  rw [add, eight] at stable
  exact stable

#print axioms complete_reader_source
#print axioms complete_writer_source
end PTX.Model.Tests.MessagePassing
