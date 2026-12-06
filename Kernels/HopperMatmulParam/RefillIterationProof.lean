import Kernels.HopperMatmulParam.LoopBackedgeProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem refill_dispatch_register_frame (counter tripCount : BitVec 32) (producer : Bool)
    (s : MachineState) (register : Register)
    (notPredicate : register≠2) (notNext : register≠9) (notX : register≠10) :
    (refillDispatch counter tripCount producer s).registers register=s.registers register := by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,
      refillAdd,flag,MachineState.advance,MachineState.write,PTX.put,notPredicate,notNext,notX]

def refillTotalSteps (counter tripCount : BitVec 32) (producer : Bool) : Nat :=
  refillSteps counter tripCount producer + if refillFlag counter tripCount && producer then 3 else 0

/-- Evidence from actual run states, not an extra consistency assumption. -/
def RefillData (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter tripCount : BitVec 32) (producer : Bool) (s final : MachineState) : Prop :=
  ((refillFlag counter tripCount && producer)=true ∧
    ∃ first second,
      first=expectResult p thread (stageIndex counter) (refillDispatch counter tripCount producer s) ∧
      TmaTransfer p initial thread O (refillTmaSpec 0) first second ∧
      TmaTransfer p initial thread O (refillTmaSpec 1) second final) ∨
  ((refillFlag counter tripCount && producer)=false ∧ final=refillDispatch counter tripCount producer s)

theorem complete_refill_iteration (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState)
    (hc : s.registers 6=some (.bits 32 counter))
    (ht : s.registers 4=some (.bits 32 tripCount))
    (hp : s.registers 0=some (.predicate producer))
    (hb : s.registers 13=some (.bits 32 (barrierWord counter)))
    (reached : runState p profile initial thread O index=s) (pc : s.pc=43) (running : s.status=.running) :
    ∃ final,runState p profile initial thread O (index+refillTotalSteps counter tripCount producer)=final ∧
      RefillData p initial thread O counter tripCount producer s final ∧
      final.pc=51 ∧ final.status=.running ∧
      final.registers=(refillDispatch counter tripCount producer s).registers ∧
      final.instruction=s.instruction+refillTotalSteps counter tripCount producer := by
  have dispatchRun:=run_refill_dispatch p initial profile thread O counter tripCount producer s index
    hc ht hp reached pc running
  have frame:=refill_dispatch_frame counter tripCount producer s pc
  by_cases active : (refillFlag counter tripCount && producer)=true
  · have hbEntry : (refillDispatch counter tripCount producer s).registers 13=
        some (.bits 32 (barrierWord counter)) :=
      (refill_dispatch_register_frame counter tripCount producer s 13
        (by decide) (by decide) (by decide)).trans hb
    obtain ⟨first,second,final,hfirst,firstRun,secondRun,finalRun,dataA,dataB,
        finalPC,finalRunning,registers,instruction⟩:=
      complete_refill_pair p initial profile thread O steps (index+refillSteps counter tripCount producer)
        complete counter (refillDispatch counter tripCount producer s) dispatchRun
        (by simpa only [active,reduceIte] using frame.1) (frame.2.1.trans running) hbEntry
    refine ⟨final,?_,Or.inl ⟨active,first,second,hfirst,dataA,dataB⟩,
      finalPC,finalRunning,registers,?_⟩
    · simpa [refillTotalSteps,active,Nat.add_assoc] using finalRun
    · rw [instruction,frame.2.2.2]
      simp [refillTotalSteps,active,Nat.add_assoc]
  · have inactive : (refillFlag counter tripCount && producer)=false := Bool.eq_false_iff.mpr active
    refine ⟨refillDispatch counter tripCount producer s,?_,Or.inr ⟨inactive,rfl⟩,
      ?_,frame.2.1.trans running,rfl,?_⟩
    · simpa [refillTotalSteps,inactive] using dispatchRun
    · simpa only [inactive,Bool.false_eq_true,reduceIte] using frame.1
    · simpa [refillTotalSteps,inactive] using frame.2.2.2

#print axioms refill_dispatch_register_frame
#print axioms complete_refill_iteration
end HopperMatmulParam
