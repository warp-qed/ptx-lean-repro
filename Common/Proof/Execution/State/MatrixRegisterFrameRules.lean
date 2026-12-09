import Common.Proof.Execution.State.MatrixRegisterRules
import Common.Proof.Execution.Collectives.LdMatrixDataRules
import Common.Proof.Execution.Collectives.MmaDataRules

namespace PTX.Model.MachineState

/-- Demand-driven frame for actual matrix writeback: registers outside the
destination tuple retain their values, independently of the matrix result. -/
theorem writeRegisters_register_frame (s : MachineState) (n : Nat)
    (destination : Fin n → Register) (values : Fin n → Scalar) (register : Register)
    (outside : ∀ i,destination i≠register) :
    (s.writeRegisters n destination values).registers register=s.registers register := by
  have frame : ∀ (keys : List (Fin n)) (state : MachineState),
      (keys.foldl (fun previous i=>previous.write (destination i) (values i)) state).registers register=
        state.registers register := by
    intro keys
    induction keys with
    | nil=>intro state;rfl
    | cons i rest ih=>
      intro state
      change (rest.foldl (fun previous j=>previous.write (destination j) (values j))
        (state.write (destination i) (values i))).registers register=state.registers register
      rw [ih]
      simp [MachineState.write,PTX.put,Ne.symm (outside i)]
  exact frame (List.finRange n) s

theorem LdMatrixData.next_register_frame {spec : LdMatrixInstruction}
    (d : LdMatrixData spec) (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (register : Register)
    (outside : ∀ i,spec.destination i≠register) :
    (d.next s geometry thread).registers register=s.registers register := by
  dsimp only [LdMatrixData.next,MachineState.advance]
  exact writeRegisters_register_frame _ _ _ _ _ outside

theorem MmaData.next_register_frame (d : MmaData) (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (spec : Mma16816Instruction)
    (register : Register) (outside : ∀ i,spec.destination i≠register) :
    (d.next s geometry thread spec).registers register=s.registers register := by
  dsimp only [MmaData.next,MachineState.advance]
  exact writeRegisters_register_frame _ _ _ _ _ outside

#print axioms writeRegisters_register_frame
#print axioms LdMatrixData.next_register_frame
#print axioms MmaData.next_register_frame
end PTX.Model.MachineState
