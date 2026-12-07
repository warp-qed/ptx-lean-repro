import Kernels.HopperMatmulParam.WitnessSelectedCollectiveLogProof
import Kernels.HopperMatmulParam.SourceCtaLoopProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- The SAME selected actual loop yields both collective and CTA clock
inventories. This does not choose a new trace or modify existing matchings. -/
theorem selected_loop_cta_collective_log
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
      (∀ iteration ∈ log, index+17 ≤ iteration.2) ∧
      ∀ returning,sourceCtaPoints returning final.events = sourceCtaPoints returning entry.events ++
        log.map (fun iteration => sourceCtaPoint p thread (iteration.2+2)) := by
  induction trace with
  | @finish index counter entry snapshot maps single a b result exit =>
    intro pc
    have clock := selected_iteration_commit_clock snapshot single admission
    refine ⟨[(counter,snapshot.computed.issued.instruction)],.finish counter _ exit,?_,by simp,?_,?_⟩
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
        collective_iteration_projection snapshot pc
    · intro iteration member
      have equal := List.mem_singleton.mp member
      subst iteration
      exact Nat.le_of_eq clock.symm
    · intro returning
      simpa only [List.map_cons,List.map_nil] using snapshot.source_cta_points returning
  | @advance index counter entry snapshot maps single a b result again count final tail ih =>
    intro pc
    have tailPC : snapshot.final.pc = 24 := by
      have frame := (loop_backedge_frame counter tripCount snapshot.refilled snapshot.refillPC).1
      simpa only [IterationSnapshot.final,again,↓reduceIte] using frame
    obtain ⟨log,tests,events,ordered,lower,cta⟩ := ih tailPC
    have clock := selected_iteration_commit_clock snapshot single admission
    have stepLower : 22 ≤ snapshot.steps := by rw [IterationSnapshot.steps,single]; omega
    refine ⟨(counter,snapshot.computed.issued.instruction)::log,
      .advance counter _ again tests,?_,?_,?_,?_⟩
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
    · intro returning
      rw [cta returning,snapshot.source_cta_points returning]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]

/-- Actual commit records identify the emitted clock stream, even if two
proof inventories use different erased counter annotations. -/
theorem collective_projection_identifies_clocks (p : Params) (thread : ThreadCoord (geometry p))
    (first last : List SourceIteration)
    (same : first.flatMap (fun iteration =>
        [matrixCollectiveEvent p thread iteration.2 0,matrixCollectiveEvent p thread iteration.2 1]) =
      last.flatMap (fun iteration =>
        [matrixCollectiveEvent p thread iteration.2 0,matrixCollectiveEvent p thread iteration.2 1])) :
    first.map Prod.snd = last.map Prod.snd := by
  induction first generalizing last with
  | nil =>
    cases last with
    | nil => rfl
    | cons item tail => simp at same
  | cons item tail ih =>
    cases last with
    | nil => simp at same
    | cons other rest =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append] at same
      have eventEq := (List.cons.inj same).1
      have points := EventOrigin.program.inj (congrArg Event.origin eventEq)
      have clocks : item.2 = other.2 := by
        simpa [matrixCollectiveEvent] using congrArg ProgramPoint.instruction points
      have tails := (List.cons.inj (List.cons.inj same).2).2
      simpa only [List.map_cons,clocks] using congrArg (List.cons other.2) (ih rest tails)

#print axioms selected_loop_cta_collective_log
#print axioms collective_projection_identifies_clocks
end HopperMatmulParam.Witness
