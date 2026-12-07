import Kernels.HopperMatmulParam.WitnessCollectiveProjectionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Exact collective controls in the selected REAL loop. Source ordinals,
clock spacing and complete event coverage are derived together. -/
theorem selected_loop_collective_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {answers : LoopAnswers}
    {tripCount : BitVec 32} {producer : Bool} {index count : Nat}
    {counter : BitVec 32} {entry final : MachineState}
    (trace : SelectedLoopTrace p initial profile thread O answers tripCount producer
      index counter entry count final)
    (admission : checkFoundationProgram program = .ok ()) :
    entry.pc = 24 →
    ∃ log : List SourceIteration,
      SourceIterationTrace tripCount counter log ∧
      wgmmaControlEvents final.events = wgmmaControlEvents entry.events ++
        log.flatMap (fun iteration => [matrixCollectiveEvent p thread iteration.2 0,
          matrixCollectiveEvent p thread iteration.2 1]) ∧
      log.Pairwise (fun first last => first.2+1 < last.2) ∧
      (∀ iteration ∈ log, index+17 ≤ iteration.2) := by
  induction trace with
  | @finish index counter entry snapshot maps single a b result exit =>
    intro pc
    have clock := selected_iteration_commit_clock snapshot single admission
    refine ⟨[(counter,snapshot.computed.issued.instruction)],.finish counter _ exit,?_,by simp,?_⟩
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        collective_iteration_projection snapshot pc
    · intro iteration member
      have equal := List.mem_singleton.mp member
      subst iteration
      exact Nat.le_of_eq clock.symm
  | @advance index counter entry snapshot maps single a b result again count final tail ih =>
    intro pc
    have tailPC : snapshot.final.pc = 24 := by
      have frame := (loop_backedge_frame counter tripCount snapshot.refilled snapshot.refillPC).1
      simpa only [IterationSnapshot.final,again,↓reduceIte] using frame
    obtain ⟨log,tests,events,ordered,lower⟩ := ih tailPC
    have clock := selected_iteration_commit_clock snapshot single admission
    have stepLower : 22 ≤ snapshot.steps := by rw [IterationSnapshot.steps,single]; omega
    refine ⟨(counter,snapshot.computed.issued.instruction)::log,
      .advance counter _ again tests,?_,?_,?_⟩
    · rw [events,collective_iteration_projection snapshot pc]
      simp only [List.flatMap_cons,List.append_assoc]
    · apply List.Pairwise.cons _ ordered
      intro last member
      have bound := lower last member
      dsimp only [Prod.snd]
      omega
    · intro iteration member
      rcases List.mem_cons.mp member with equal | rest
      · subst iteration
        exact Nat.le_of_eq clock.symm
      · have bound := lower iteration rest
        omega

#print axioms selected_loop_collective_log
end HopperMatmulParam.Witness
