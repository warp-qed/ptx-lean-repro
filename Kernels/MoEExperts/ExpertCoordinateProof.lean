import Kernels.MoEExperts.CoordinateRunRules
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def expertWord (p : Params) (thread : ThreadCoord (geometry p)) : BitVec 32 :=
  BitVec.ofNat 32 thread.block.z.val
def expertState (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : MachineState :=
  (coordinatePrefix p thread s 8).advance.write 16 (.bits 32 (expertWord p thread))

theorem expert_source_fetch : program[17]?=some
    ⟨none,.scalar (.move (.unsigned .w32) 16 (.special .ctaidZ))⟩ := rfl
theorem actual_expert_coordinate (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (coordinatePrefix p thread s 8).evalOpcode (geometry p) thread profile (memory p) O
      (.scalar (.move (.unsigned .w32) 16 (.special .ctaidZ)))=.ok (expertState p thread s) := by
  simp [expertState,expertWord,MachineState.evalOpcode,MachineState.evalScalar,MachineState.readMoveOperand,
    MachineState.operand,MachineState.requireType,ScalarType.accepts,IntegerWidth.bits,specialRegisterValue,
    geometry,pure,Except.pure,bind,Except.bind]
  all_goals exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

theorem complete_expert_coordinate (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    runState p profile thread O 18=expertState p thread (runState p profile thread O 9) := by
  have reached:=complete_coordinates p profile thread O steps complete 8 (by omega)
  have parameters:=complete_parameter_prefix p profile thread O steps complete 9 (by omega)
  have frame:=coordinate_prefix_frame p thread (runState p profile thread O 9) 8 (by omega)
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p) O 17
    (coordinatePrefix p thread (runState p profile thread O 9) 8)
    (expertState p thread (runState p profile thread O 9))
    (.scalar (.move (.unsigned .w32) 16 (.special .ctaidZ))) reached
    (frame.2.1.trans parameters.2.1)
    (by rw [frame.1,parameters.1];exact expert_source_fetch)
    (actual_expert_coordinate p profile thread O _)

theorem expert_word_nat (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2) :
    (expertWord p thread).toNat=thread.block.z.val ∧ thread.block.z.val<2 := by
  have bound : thread.block.z.val<2 := by simpa only [geometry,grids] using thread.block.z.isLt
  exact ⟨by
    change thread.block.z.val%4294967296=thread.block.z.val
    exact Nat.mod_eq_of_lt (by omega),bound⟩

theorem expert_registers (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (expertState p thread s).registers 11=some (Scalar.bits 32 (colWord p thread)) ∧
    (expertState p thread s).registers 15=some (Scalar.bits 32 (rowWord p thread)) ∧
    (expertState p thread s).registers 16=some (Scalar.bits 32 (expertWord p thread)) := by
  have indices:=coordinates_actual_indices p thread s
  simpa [expertState,MachineState.advance,MachineState.write,PTX.put] using
    (show (coordinatePrefix p thread s 8).registers 11=some (Scalar.bits 32 (colWord p thread)) ∧
      (coordinatePrefix p thread s 8).registers 15=some (Scalar.bits 32 (rowWord p thread)) ∧
      some (Scalar.bits 32 (expertWord p thread))=some (Scalar.bits 32 (expertWord p thread)) from ⟨indices.1,indices.2,rfl⟩)

theorem expert_keeps_parameters (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) :
    (expertState p thread s).registers (slotDst slot)=s.registers (slotDst slot) := by
  have frame:=coordinates_keep_parameter_registers p thread s slot
  have different : slotDst slot≠16 := by fin_cases slot <;> decide
  simpa [expertState,MachineState.advance,MachineState.write,PTX.put,different,Ne.symm different] using frame

#print axioms expert_source_fetch
#print axioms actual_expert_coordinate
#print axioms complete_expert_coordinate
#print axioms expert_word_nat
#print axioms expert_registers
#print axioms expert_keeps_parameters
end MoEExperts
