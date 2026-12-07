import Kernels.HopperMatmulParam.WitnessOrderedObjectLogProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
/-- Ordered actual wait clocks, including real refill branches. The ordering
is derived from source-run indices and can be used to validate ONE chosen
serialization without restricting the universal correctness theorem. -/
theorem selected_loop_ordered_object_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {answers : LoopAnswers}
    {tripCount : BitVec 32} {producer : Bool} {index count : Nat}
    {counter : BitVec 32} {entry final : MachineState}
    (trace : SelectedLoopTrace p initial profile thread O answers tripCount producer
      index counter entry count final)
    (admission : checkFoundationProgram program=.ok ()) :
    ∃ log : List ObjectIteration,
      SourceIterationTrace tripCount counter (log.map (fun item=>(item.counter,item.clock))) ∧
      (∀ item∈log,ObjectIterationSource p initial profile thread O tripCount producer item) ∧
      objectEvents final.events=objectEvents entry.events++log.flatMap (fun item=>item.events p thread) ∧
      log.Pairwise (fun first last=>first.clock + 19 < last.clock) ∧
      (∀ item∈log,index+9 ≤ item.clock) := by
  induction trace with
  | @finish index counter entry snapshot maps single a b result exit=>
    obtain ⟨added,refill,events⟩:=selected_iteration_object_events snapshot single
    let item : ObjectIteration:=⟨counter,(stagePrefix counter entry 8).instruction,added⟩
    have clock:=selected_iteration_wait_clock snapshot single admission
    refine ⟨[item],.finish counter item.clock exit,?_,?_,by simp,?_⟩
    · intro actual member
      have equal:=List.mem_singleton.mp member
      subst actual
      exact ⟨index,entry,snapshot,maps,single,rfl,refill⟩
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using events
    · intro actual member
      have equal:=List.mem_singleton.mp member
      subst actual
      change index+9≤(stagePrefix counter entry 8).instruction
      omega
  | @advance index counter entry snapshot maps single a b result again count final tail ih=>
    obtain ⟨added,refill,events⟩:=selected_iteration_object_events snapshot single
    obtain ⟨log,tests,actual,tailEvents,ordered,lower⟩:=ih
    let item : ObjectIteration:=⟨counter,(stagePrefix counter entry 8).instruction,added⟩
    have clock:=selected_iteration_wait_clock snapshot single admission
    have stepLower : 22 ≤ snapshot.steps := by rw [IterationSnapshot.steps,single];omega
    refine ⟨item::log,.advance counter item.clock again tests,?_,?_,?_,?_⟩
    · intro current member
      rcases List.mem_cons.mp member with same | rest
      · subst current;exact ⟨index,entry,snapshot,maps,single,rfl,refill⟩
      · exact actual current rest
    · rw [tailEvents,events]
      simp only [List.flatMap_cons,List.append_assoc]
      rfl
    · apply List.Pairwise.cons _ ordered
      intro last member
      have bound:=lower last member
      change (stagePrefix counter entry 8).instruction + 19 < last.clock
      omega
    · intro current member
      rcases List.mem_cons.mp member with same | rest
      · subst current
        change index+9≤(stagePrefix counter entry 8).instruction
        omega
      · have bound:=lower current rest
        omega

#print axioms selected_iteration_wait_clock
#print axioms selected_loop_ordered_object_log
end HopperMatmulParam.Witness
