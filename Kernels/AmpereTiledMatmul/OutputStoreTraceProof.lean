import Kernels.AmpereTiledMatmul.KLoopOutputControlProof
import Common.Proof.Execution.Memory.MemoryDataRules

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def outputStoreInstruction (i : Fin 4) : ScalarStore :=
  ⟨.float .f32,.global,⟨.weak,none,.generic⟩,.register (49+i.val),
    ⟨.register (if i.val<2 then 37 else 38),BitVec.ofNat 32 (4*(i.val%2))⟩⟩

def outputStoreAddress (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 4) : BitVec 64 :=
  (if i.val<2 then outputFirstAddress p thread p.n p.c
   else outputSecondAddress p thread p.n p.c)+BitVec.ofNat 64 (4*(i.val%2))

noncomputable def outputStorePayload (last : Fin 4 → ℝ) (i : Fin 4) : EncodedScalar :=
  ⟨4,by decide,realBytes .f32 (last i)⟩

theorem output_store_instruction_fetch (i : Fin 4) :
    program[104+i.val]?=some ⟨none,.store (outputStoreInstruction i)⟩ := by
  fin_cases i <;> rfl

/-- Actual data-event evidence; the footprint is obtained from the unified
memory constructor, never manufactured from the intended output allocation. -/
def OutputStoreData (p : Params) (thread : ThreadCoord (geometry p))
    (last : Fin 4 → ℝ) (i : Fin 4) (before next : MachineState) : Prop :=
  ∃ access : MemoryAccess SymbolicByte,
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread)
      .global (outputStoreAddress p thread i) (outputStorePayload last i)=.ok access ∧
    next=(before.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance

theorem output_store_data_of_eval (p : Params) (thread : ThreadCoord (geometry p))
    (last : Fin 4 → ℝ) (i : Fin 4) (before next : MachineState)
    (first : before.registers 37=some (.bits 64 (outputFirstAddress p thread p.n p.c)))
    (second : before.registers 38=some (.bits 64 (outputSecondAddress p thread p.n p.c)))
    (accumulators : ∀ j : Fin 4,before.registers (49+j.val)=some (.real .f32 (last j)))
    (eval : before.evalStore (geometry p) thread (memory p) (outputStoreInstruction i)=.ok next) :
    OutputStoreData p thread last i before next := by
  obtain ⟨raw,value,encoded,access,hraw,hvalue,_,hencoded,_,_,_,_,haccess,_,_,_,hnext⟩:=
    MachineState.evalStore_data_provenance before next (geometry p) thread (memory p)
      (outputStoreInstruction i) eval
  have pointer : before.memoryPointer (geometry p) thread (outputStoreInstruction i).address=
      .ok (outputStoreAddress p thread i):=by
    fin_cases i <;>
      simp [outputStoreInstruction,outputStoreAddress,MachineState.memoryPointer,
        MachineState.operand,MachineState.pointerBits,first,second,pure,Except.pure,bind,Except.bind]
  have operand : before.operand (geometry p) thread (outputStoreInstruction i).value=
      .ok (.real .f32 (last i)):=by
    simp [outputStoreInstruction,MachineState.operand,accumulators i]
  have rawEq : raw=outputStoreAddress p thread i:=Except.ok.inj (hraw.symm.trans pointer)
  have valueEq : value=.real .f32 (last i):=Except.ok.inj (hvalue.symm.trans operand)
  subst raw
  subst value
  have knownEncode : encodeMemoryValue (outputStoreInstruction i).type (.real .f32 (last i))=
      some (outputStorePayload last i):=rfl
  have encodedEq : encoded=outputStorePayload last i:=
    Option.some.inj (hencoded.symm.trans knownEncode)
  subst encoded
  exact ⟨access,haccess,hnext⟩

/-- The four original store instructions, recovered from any complete actual
run. All bytes/pointers are still checked by the unified interpreter. -/
theorem actual_output_store_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (s : MachineState) (last : Fin 4 → ℝ)
    (hstart : runState p profile thread O index=s) (hpc : s.pc=104) (hs : s.status=.running)
    (first : s.registers 37=some (.bits 64 (outputFirstAddress p thread p.n p.c)))
    (second : s.registers 38=some (.bits 64 (outputSecondAddress p thread p.n p.c)))
    (accumulators : ∀ i : Fin 4,s.registers (49+i.val)=some (.real .f32 (last i))) :
    ∀ count,count≤4 →
      (runState p profile thread O (index+count)).pc=104+count ∧
      (runState p profile thread O (index+count)).status=.running ∧
      (runState p profile thread O (index+count)).registers=s.registers ∧
      (runState p profile thread O (index+count)).query=s.query ∧
      (runState p profile thread O (index+count)).instruction=s.instruction+count ∧
      ∀ i : Fin 4,i.val<count →
        OutputStoreData p thread last i
          (runState p profile thread O (index+i.val))
          (runState p profile thread O (index+i.val+1)) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero,hstart]
    exact ⟨by simpa using hpc,hs,rfl,rfl,by simp,by intro i impossible;omega⟩
  | succ count ih=>
    obtain ⟨pc,status,registers,query,clock,data⟩:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    have before:=MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O steps (index+count) hexit status
    obtain ⟨next,eval,runNext⟩:=MachineState.run_unconditional_opcode_success_of_exit
      program (geometry p) thread profile (memory p) O steps (index+count)
      (.store (outputStoreInstruction i)) hexit before status
      (by change program[(runState p profile thread O (index+count)).pc]?=_
          rw [pc];exact output_store_instruction_fetch i)
    change (runState p profile thread O (index+count)).evalStore (geometry p) thread (memory p)
      (outputStoreInstruction i)=.ok next at eval
    have actualData:=output_store_data_of_eval p thread last i
      (runState p profile thread O (index+count)) next
      (by rw [registers];exact first) (by rw [registers];exact second)
      (by intro j;rw [registers];exact accumulators j) eval
    have frame:=MachineState.evalStore_state_frame _ next (geometry p) thread (memory p)
      (outputStoreInstruction i) eval
    change runState p profile thread O (index+(count+1))=next at runNext
    rw [runNext]
    refine ⟨by rw [frame.1,pc];omega,frame.2.2.2.1.trans status,
      frame.2.2.2.2.trans registers,frame.2.2.1.trans query,
      by rw [frame.2.1,clock];omega,?_⟩
    intro j below
    by_cases earlier : j.val<count
    · exact data j earlier
    · have equal : j=i:=Fin.ext (by dsimp only [i];omega)
      subst j
      change OutputStoreData p thread last i (runState p profile thread O (index+count))
        (runState p profile thread O (index+(count+1)))
      rw [runNext]
      exact actualData

#print axioms output_store_instruction_fetch
#print axioms output_store_data_of_eval
#print axioms actual_output_store_prefix


/-- The original four stores are followed by the original ret, and the
completed thread cannot add later memory events after that exit. -/
theorem actual_output_store_exit (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (s : MachineState) (last : Fin 4 → ℝ)
    (hstart : runState p profile thread O index=s) (hpc : s.pc=104) (hs : s.status=.running)
    (first : s.registers 37=some (.bits 64 (outputFirstAddress p thread p.n p.c)))
    (second : s.registers 38=some (.bits 64 (outputSecondAddress p thread p.n p.c)))
    (accumulators : ∀ i : Fin 4,s.registers (49+i.val)=some (.real .f32 (last i))) :
    runState p profile thread O steps=
      exitResult p thread (runState p profile thread O (index+4)) ∧
    index+5≤steps ∧
    ∀ i : Fin 4,OutputStoreData p thread last i
      (runState p profile thread O (index+i.val))
      (runState p profile thread O (index+i.val+1)) := by
  obtain ⟨pc,status,_,_,_,data⟩:=
    actual_output_store_prefix p profile thread O steps index hexit s last
      hstart hpc hs first second accumulators 4 (by decide)
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) O steps (index+4) hexit status
  have lower : index+5≤steps:=by omega
  let finalStore:=runState p profile thread O (index+4)
  have pcFinal : finalStore.pc=108:=pc
  have runExit:=MachineState.run_step_of_eval program (geometry p) thread profile
    (memory p) O (index+4) finalStore (exitResult p thread finalStore) (.scalar .exit)
    rfl status (by rw [pcFinal];rfl) (by
      simp [exitResult,MachineState.evalOpcode,MachineState.evalScalar,MachineState.advance,
        geometry,LaunchGeometry.threadId,pure,Except.pure])
  change runState p profile thread O (index+5)=exitResult p thread finalStore at runExit
  have exitStatus : (runState p profile thread O (index+5)).status=.exited:=by
    rw [runExit]
    rfl
  have freeze:=MachineState.run_after_exit program (geometry p) thread profile (memory p) O
    (index+5) (steps-(index+5)) exitStatus
  have time : index+5+(steps-(index+5))=steps:=by omega
  rw [time] at freeze
  exact ⟨freeze.trans runExit,lower,by intro i;exact data i i.isLt⟩

/-- Complete active-thread control/data-event boundary for the original
launch. The stored reals are linked to actual MMA history, not yet identified
with the specification's product. No noMixed/EnabledMemoryLaws premise. -/
theorem consistent_active_complete_output_trace (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ last : Fin 4 → ℝ,
      96+15*(p.k.toNat/16)≤e.execution.steps thread ∧
      runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)=
        exitResult p thread (runState p profile thread (e.execution.oracle thread)
          (95+15*(p.k.toNat/16))) ∧
      (∀ i : Fin 4,OutputStoreData p thread last i
        (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val))
        (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+i.val+1))) ∧
      AccumulationHistory p profile initial e w thread 75 (fun _=>0) (p.k.toNat/16) last := by
  obtain ⟨s,last,runStart,pc,status,first,second,accumulators,history⟩:=
    consistent_active_output_addresses p profile initial a b pre e consistent complete w constraints thread active
  obtain ⟨final,lower,data⟩:=actual_output_store_exit p profile thread (e.execution.oracle thread)
    (e.execution.steps thread) (91+15*(p.k.toNat/16)) (complete thread) s last
    runStart pc status first second accumulators
  have time4 : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  have time5 : 91+15*(p.k.toNat/16)+5=96+15*(p.k.toNat/16):=by omega
  rw [time4] at final
  rw [time5] at lower
  exact ⟨last,lower,final,data,history⟩

#print axioms actual_output_store_exit
#print axioms consistent_active_complete_output_trace

end AmpereTiledMatmul.Verification
