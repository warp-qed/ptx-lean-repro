import Kernels.HopperMatmulParam.WitnessWgmmaGroupRulesProof
import Kernels.HopperMatmulParam.WitnessCollectiveProjectionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

structure MatrixNumericalIteration where
  counter : BitVec 32
  clock : Nat
  id : Nat
  record : WgmmaIssueRecord multiplySpec.n

def MatrixNumericalFacts
    (p : Params) (initial : InitialMemory) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (thread : ThreadCoord (geometry p)) (item : MatrixNumericalIteration) : Prop :=
  item.record.a = (matrixAnswers p initial a b thread).a item.counter.toNat ∧
  item.record.b = (matrixAnswers p initial a b thread).b item.counter.toNat ∧
  item.record.accumulator = threadMatrixPrefix p a b thread item.counter.toNat ∧
  item.record.result = threadMatrixPrefix p a b thread (item.counter.toNat+1) ∧
  item.record.accumulate = true

theorem selected_iteration_issue_clock
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (single : snapshot.computed.steps = 19) (admission : checkFoundationProgram program = .ok ()) :
    (descriptorPrefix counter snapshot.computed.waited 5).instruction = index+16 := by
  have commit := selected_iteration_commit_clock snapshot single admission
  have dataClock : snapshot.computed.issued.instruction =
      (descriptorPrefix counter snapshot.computed.waited 5).instruction+1 := by
    rw [snapshot.computed.valid.nextState]
    unfold MachineState.WgmmaData.next
    dsimp only [MachineState.advance]
    rw [MachineState.writeRegisters_instruction]
  omega

/-- Actual numerical records for the selected execution, independent of
the final memory witness and WGMMA result rule. It also retains complete
source projection and source-ordinal metadata for later group alignment. -/
theorem selected_loop_numerical_log
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p))
    {producer : Bool} {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : SelectedLoopTrace p initial profile thread (matrixOracle p initial a b thread)
      (matrixAnswers p initial a b thread) p.slices producer index counter entry count final) :
    entry.pc = 24 → entry.status = .running → counter.toNat < p.slices.toNat →
    (∀ element : Fin 4, entry.registers (30+element.val) =
      some (.real .f32 (threadMatrixPrefix p a b thread counter.toNat element))) →
    ∃ log : List MatrixNumericalIteration,
      SourceIterationTrace p.slices counter (log.map (fun item => (item.counter,item.clock))) ∧
      sourceWgmmaPoints final.events = sourceWgmmaPoints entry.events ++
        log.map (fun item => sourceComputePoint p thread (item.counter,item.clock)) ∧
      log.Pairwise (fun first last => first.clock < last.clock) ∧
      (∀ item ∈ log, index+16 ≤ item.clock) ∧
      (∀ item ∈ log,
        (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? item.id =
          some (sourceComputePoint p thread (item.counter,item.clock),⟨multiplySpec.n,item.record⟩) ∧
        MatrixNumericalFacts p initial a b thread item) := by
  have admission := (kernel_admitted p profile initial).instructions
  induction trace with
  | @finish index counter entry snapshot maps single aValues bValues dValues exit =>
    intro pc running before registers
    obtain ⟨id,here⟩ := compute_actual_issue_graph p profile initial
      (matrixObserved p profile initial a b pre) w (kernel_admitted p profile initial)
      (matrix_observed_complete p profile initial a b pre) thread index counter entry
      snapshot.computed snapshot.computeRun pc running
    let item : MatrixNumericalIteration := ⟨counter,
      (descriptorPrefix counter snapshot.computed.waited 5).instruction,id,
      snapshot.computed.data.record (descriptorPrefix counter snapshot.computed.waited 5)⟩
    have clock := selected_iteration_issue_clock snapshot single admission
    refine ⟨[item],.finish counter item.clock exit,?_,by simp,?_,?_⟩
    · simpa only [List.map_cons,List.map_nil,List.singleton_append,List.append_nil] using snapshot.source_wgmma_points
    · intro actual member
      have equal := List.mem_singleton.mp member
      subst actual
      exact Nat.le_of_eq clock.symm
    · intro actual member
      have equal := List.mem_singleton.mp member
      subst actual
      refine ⟨here,aValues,bValues,snapshot.computed.record_accumulator
        (threadMatrixPrefix p a b thread counter.toNat) registers,dValues,snapshot.computed.record_layout.2.2.2.2⟩
  | @advance index counter entry snapshot maps single aValues bValues dValues again count final tail ih =>
    intro pc running before registers
    obtain ⟨id,here⟩ := compute_actual_issue_graph p profile initial
      (matrixObserved p profile initial a b pre) w (kernel_admitted p profile initial)
      (matrix_observed_complete p profile initial a b pre) thread index counter entry
      snapshot.computed snapshot.computeRun pc running
    let item : MatrixNumericalIteration := ⟨counter,
      (descriptorPrefix counter snapshot.computed.waited 5).instruction,id,
      snapshot.computed.data.record (descriptorPrefix counter snapshot.computed.waited 5)⟩
    have frame := loop_backedge_frame counter p.slices snapshot.refilled snapshot.refillPC
    have nextPC : snapshot.final.pc = 24 := by simpa only [IterationSnapshot.final,again,↓reduceIte] using frame.1
    have nextRunning : snapshot.final.status = .running := frame.2.1.trans snapshot.refillRunning
    have nextRegisters : ∀ element : Fin 4,snapshot.final.registers (30+element.val) =
        some (.real .f32 (threadMatrixPrefix p a b thread (nextCounter counter).toNat element)) := by
      intro element
      rw [snapshot.final_accumulators element,dValues,next_counter_nat counter p.slices before]
      rfl
    obtain ⟨log,tests,events,ordered,lower,actual⟩ := ih nextPC nextRunning
      ((loop_flag_nat counter p.slices).mp again) nextRegisters
    have clock := selected_iteration_issue_clock snapshot single admission
    have steps := iteration_steps_positive snapshot
    refine ⟨item::log,.advance counter item.clock again tests,?_,?_,?_,?_⟩
    · rw [events,snapshot.source_wgmma_points]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
      rfl
    · apply List.Pairwise.cons _ ordered
      intro last member
      have bound := lower last member
      change (descriptorPrefix counter snapshot.computed.waited 5).instruction < last.clock
      omega
    · intro current member
      rcases List.mem_cons.mp member with same | rest
      · subst current
        exact Nat.le_of_eq clock.symm
      · have bound := lower current rest
        omega
    · intro current member
      rcases List.mem_cons.mp member with same | rest
      · subst current
        refine ⟨here,aValues,bValues,snapshot.computed.record_accumulator
          (threadMatrixPrefix p a b thread counter.toNat) registers,dValues,snapshot.computed.record_layout.2.2.2.2⟩
      · exact actual current rest

#print axioms selected_loop_numerical_log
end HopperMatmulParam.Witness
