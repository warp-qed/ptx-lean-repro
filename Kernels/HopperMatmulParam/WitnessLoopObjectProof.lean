import Kernels.HopperMatmulParam.WitnessRefillObjectProof
import Kernels.HopperMatmulParam.SourceCtaLoopProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- One projected object-event block remains tied to an ACTUAL source
iteration and its actual refill snapshots. This inventory is proof data. -/
def ObjectIterationSource (p : Params) (initial : InitialMemory)
    (profile : MachineProfile) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (tripCount : BitVec 32) (producer : Bool) (iteration : ObjectIteration) : Prop :=
  ∃ (index : Nat) (entry : MachineState)
      (snapshot : IterationSnapshot p initial profile thread O index
        iteration.counter tripCount producer entry),
    (∀ role : Fin 2,entry.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))) ∧
    snapshot.computed.steps=19 ∧
      iteration.clock=(stagePrefix iteration.counter entry 8).instruction ∧
      RefillObjectLog p initial thread O iteration.counter tripCount producer
        snapshot.computed.final snapshot.refilled iteration.refills

theorem selected_loop_object_log
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {answers : LoopAnswers}
    {tripCount : BitVec 32} {producer : Bool} {index count : Nat}
    {counter : BitVec 32} {entry final : MachineState}
    (trace : SelectedLoopTrace p initial profile thread O answers tripCount producer
      index counter entry count final) :
    ∃ log : List ObjectIteration,
      SourceIterationTrace tripCount counter (log.map (fun item=>(item.counter,item.clock))) ∧
      (∀ item∈log,ObjectIterationSource p initial profile thread O tripCount producer item) ∧
      objectEvents final.events=objectEvents entry.events++
        log.flatMap (fun item=>item.events p thread) := by
  induction trace with
  | @finish index counter entry snapshot maps single a b result exit=>
    obtain ⟨added,refill,events⟩:=selected_iteration_object_events snapshot single
    let item : ObjectIteration:=⟨counter,(stagePrefix counter entry 8).instruction,added⟩
    refine ⟨[item],?_,?_,?_⟩
    · exact .finish counter item.clock exit
    · intro actual member
      have equal:=List.mem_singleton.mp member
      subst actual
      exact ⟨index,entry,snapshot,maps,single,rfl,refill⟩
    · simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using events
  | @advance index counter entry snapshot maps single a b result again count final tail ih=>
    obtain ⟨added,refill,events⟩:=selected_iteration_object_events snapshot single
    obtain ⟨log,tests,actual,tailEvents⟩:=ih
    let item : ObjectIteration:=⟨counter,(stagePrefix counter entry 8).instruction,added⟩
    refine ⟨item::log,.advance counter item.clock again tests,?_,?_⟩
    · intro current member
      rcases List.mem_cons.mp member with same | rest
      · subst current
        exact ⟨index,entry,snapshot,maps,single,rfl,refill⟩
      · exact actual current rest
    · rw [tailEvents,events]
      simp only [List.flatMap_cons,List.append_assoc]
      rfl

#print axioms selected_loop_object_log
end HopperMatmulParam.Witness
