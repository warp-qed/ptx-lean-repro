import Kernels.HopperMatmulParam.InitialPairProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def prefillSteps (p : Params) (thread : ThreadCoord (geometry p)) : Nat :=
  if producerFlag p thread then 18 else 9

def PrefillData (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (entry final : MachineState) : Prop :=
  (producerFlag p thread=true ∧ ∃ a0 b0 a1,
    TmaTransfer p initial thread O (initialTmaSpec 0 0) (expectResult p thread 0 entry) a0 ∧
    TmaTransfer p initial thread O (initialTmaSpec 0 1) a0 b0 ∧
    TmaTransfer p initial thread O (initialTmaSpec 1 0) (expectResult p thread 1 b0) a1 ∧
    TmaTransfer p initial thread O (initialTmaSpec 1 1) a1 final) ∨
  (producerFlag p thread=false ∧ final=entry)

theorem prefill_entry_control (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (pc : s.pc=4) :
    (prefillEntry p thread s).pc=(if producerFlag p thread then 12 else 18) ∧
    (prefillEntry p thread s).status=s.status := by
  have frame:=first_barrier_frame p thread s pc
  have hp : (afterFirstBarrier p thread s).pc=11 := by
    change (firstBarrierState p thread s).pc+1=11
    omega
  have hs : (afterFirstBarrier p thread s).status=s.status := frame.2.1
  cases flag : producerFlag p thread <;> simp [prefillEntry,flag,MachineState.advance,hp,hs]

theorem complete_prefill (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited) :
    ∃ final,runState p profile initial thread O (prefillSteps p thread)=final ∧
      final.pc=18 ∧ final.status=.running ∧
      PrefillData p initial thread O
        (prefillEntry p thread (runState p profile initial thread O 4)) final := by
  let s:=runState p profile initial thread O 4
  let entry:=prefillEntry p thread s
  have entryEq : s=fixedEntry p thread:=actual_fixed_entry p profile initial a b pre thread O
  have sPC : s.pc=4:=by rw [entryEq];exact (fixed_entry_inputs p thread).2.2.2.2.1
  have sRunning : s.status=.running:=by rw [entryEq];rfl
  have entryControl:=prefill_entry_control p thread s sPC
  have dispatched:=run_to_prefill_dispatch p profile initial thread O s sPC sRunning
    (by rw [entryEq];exact actual_to_first_barrier p profile initial a b pre thread O)
  cases flag : producerFlag p thread
  · have runEntry : runState p profile initial thread O 9=entry := by
      simpa only [firstBarrierSteps,flag,Bool.false_eq_true,reduceIte] using dispatched
    refine ⟨entry,?_,?_,entryControl.2.trans sRunning,Or.inr ⟨flag,rfl⟩⟩
    · simpa only [prefillSteps,flag,Bool.false_eq_true,reduceIte] using runEntry
    · simpa only [flag,Bool.false_eq_true,reduceIte] using entryControl.1
  · have runEntry : runState p profile initial thread O 12=entry := by
      simpa only [firstBarrierSteps,flag,reduceIte] using dispatched
    have entryPC : entry.pc=12 := by
      simpa only [flag,reduceIte] using entryControl.1
    have entryRunning : entry.status=.running:=entryControl.2.trans sRunning
    obtain ⟨a0,b0,runExpect0,runA0,runB0,dataA0,dataB0,pc0,regs0,status0,instr0⟩:=
      actual_initial_tma_pair p profile initial thread O steps 12 complete 0 entry runEntry
        (by simpa using entryPC) entryRunning
    change runState p profile initial thread O 15=b0 at runB0
    have b0PC : b0.pc=15 := by rw [pc0,entryPC]
    obtain ⟨a1,b1,runExpect1,runA1,runB1,dataA1,dataB1,pc1,regs1,status1,instr1⟩:=
      actual_initial_tma_pair p profile initial thread O steps 15 complete 1 b0 runB0
        (by simpa using b0PC) (status0.trans entryRunning)
    change runState p profile initial thread O 18=b1 at runB1
    refine ⟨b1,?_,?_,status1.trans (status0.trans entryRunning),?_⟩
    · simpa only [prefillSteps,flag,reduceIte] using runB1
    · rw [pc1,b0PC]
    · exact Or.inl ⟨flag,a0,b0,a1,dataA0,dataB0,dataA1,dataB1⟩

#print axioms prefill_entry_control
#print axioms complete_prefill
end HopperMatmulParam
