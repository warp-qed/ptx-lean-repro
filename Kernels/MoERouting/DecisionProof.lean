import Kernels.MoERouting.Proof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

noncomputable def compared (s : MachineState) (left right : ℝ) : MachineState :=
  s.advance.write 0 (.predicate (decide (right≤left)))
noncomputable def selectedState (s : MachineState) (left right : ℝ) : MachineState :=
  (compared s left right).advance.write 6 (.bits 32 (routeWord left right))

theorem compare_actual_registers (p : Params) (t : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState) (left right : ℝ)
    (ha : s.registers 12=some (.real .f32 left))
    (hb : s.registers 13=some (.real .f32 right)) :
    s.evalScalar (geometry p) t profile oracle
      (.compare .ge (.float .f32) 0 none (.register 12) (.register 13) none)=
        .ok (compared s left right) := by
  classical
  simp [MachineState.evalScalar,MachineState.operand,MachineState.real,ha,hb,
    realCompare,combinePredicates,compared,pure,Except.pure,bind,Except.bind]

theorem select_actual_predicate (p : Params) (t : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (s : MachineState) (left right : ℝ) :
    (compared s left right).evalScalar (geometry p) t profile oracle
      (.select (.unsigned .w32) 6 (.immediate (.bits 32 0)) (.immediate (.bits 32 1)) ⟨0,false⟩)=
        .ok (selectedState s left right) := by
  classical
  by_cases choose : right≤left <;>
    simp [MachineState.evalScalar,MachineState.operand,MachineState.requireMoveType,
      MachineState.moveTypeAccepts,ScalarType.acceptsRegister,ScalarType.accepts,IntegerWidth.bits,MachineState.predicate,compared,selectedState,MachineState.write,
      PTX.put,routeWord,selected,choose,pure,Except.pure,bind,Except.bind]
  all_goals exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

theorem actual_decision_segment (p : Params) (t : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle)
    (steps : Nat) (s : MachineState) (left right : ℝ)
    (reached : MachineState.run program (geometry p) t profile (memory p) oracle steps=s)
    (running : s.status=.running) (pc : s.pc=15)
    (ha : s.registers 12=some (.real .f32 left))
    (hb : s.registers 13=some (.real .f32 right)) :
    MachineState.run program (geometry p) t profile (memory p) oracle (steps+2)=
      selectedState s left right := by
  have first:=MachineState.run_step_of_eval program (geometry p) t profile (memory p) oracle
    steps s (compared s left right)
    (.scalar (.compare .ge (.float .f32) 0 none (.register 12) (.register 13) none))
    reached running (by rw [pc];rfl) (compare_actual_registers p t profile oracle s left right ha hb)
  have nextRunning : (compared s left right).status=.running := running
  have nextPC : (compared s left right).pc=16 := by
    change s.pc+1=16
    omega
  exact MachineState.run_step_of_eval program (geometry p) t profile (memory p) oracle
    (steps+1) (compared s left right) (selectedState s left right)
    (.scalar (.select (.unsigned .w32) 6 (.immediate (.bits 32 0))
      (.immediate (.bits 32 1)) ⟨0,false⟩))
    first nextRunning (by rw [nextPC];rfl) (select_actual_predicate p t profile oracle s left right)

theorem actual_route_register (s : MachineState) (left right : ℝ) :
    (selectedState s left right).registers 6=some (.bits 32 (routeWord left right)) := by
  simp [selectedState,MachineState.write,PTX.put]

theorem actual_decision_preserves_events_and_query (s : MachineState) (left right : ℝ) :
    (selectedState s left right).events=s.events ∧
      (selectedState s left right).query=s.query := ⟨rfl,rfl⟩

#print axioms compare_actual_registers
#print axioms select_actual_predicate
#print axioms actual_decision_segment
#print axioms actual_route_register
#print axioms actual_decision_preserves_events_and_query
end MoERouting
