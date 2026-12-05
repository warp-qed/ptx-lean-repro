import Kernels.AmpereTiledMatmul.KLoopRegisterFrameProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shared_initial_output_registers (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b c : BitVec 64) (s : MachineState)
    (active : tileInactive p thread m n=false)
    (hn : s.registers 2=some (.bits 32 n))
    (hc : s.registers 27=some (.bits 64 c)) :
    OutputAddressRegisters p thread n c (sharedInitPrefix p thread m n k a b s 29) := by
  obtain ⟨row,column,_,lane,_,_⟩:=tile_address_registers p thread m n k s active
  have keepN:=shared_initial_keeps_parameters p thread m n k a b s active 4
  have keepC:=shared_initial_keeps_parameters p thread m n k a b s active 2
  constructor
  · simpa [sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      MachineState.write,MachineState.advance,PTX.put] using lane
  · simpa [sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      MachineState.write,MachineState.advance,PTX.put] using row
  · simpa [sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      MachineState.write,MachineState.advance,PTX.put] using column
  · exact keepN.trans hn
  · exact keepC.trans hc

/-- The original Pre and fixed-input candidate recover the output-address
registers after the full actual K loop, without enabling memory laws. -/
theorem consistent_active_output_entry (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ (outputEntry : MachineState) (last : Fin 4 → ℝ),
      runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))=outputEntry ∧
      outputEntry.pc=90 ∧ outputEntry.status=.running ∧
      OutputAddressRegisters p thread p.n p.c outputEntry ∧
      LoopRegisters p thread (launchReadParams p)
        (pointerAt (aCopySource p thread p.n p.k p.a) (p.k.toNat/16))
        (pointerAt (bCopySource p thread p.n p.k p.b) (p.k.toNat/16))
        (counterAt 0 (p.k.toNat/16)) last outputEntry ∧
      AccumulationHistory p profile initial e w thread 75 (fun _=>0) (p.k.toNat/16) last := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  have paths:=consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread
  have entry : runState p profile thread (e.execution.oracle thread) 75=
      sharedInitPrefix p thread p.m p.n p.k p.a p.b
        (runState p profile thread (e.execution.oracle thread) 6) 29:=by
    rcases paths with inactive | entered
    · rw [active] at inactive
      cases inactive.1
    · exact entered.2
  have hn : (runState p profile thread (e.execution.oracle thread) 6).registers 2=
      some (.bits 32 p.n):=by
    simpa [expectedParameterValue,slotDst] using
      consistent_parameter_registers p profile initial a b pre e consistent complete thread 4
  have hc : (runState p profile thread (e.execution.oracle thread) 6).registers 27=
      some (.bits 64 p.c):=by
    simpa [expectedParameterValue,slotDst] using
      consistent_parameter_registers p profile initial a b pre e consistent complete thread 2
  have startOutput : OutputAddressRegisters p thread p.n p.c s:=by
    rw [←runStart,entry]
    exact shared_initial_output_registers p thread p.m p.n p.k p.a p.b p.c _ active hn hc
  have allActive : ∀ earlier,earlier<p.k.toNat/16 →
      loopInactive (counterAt 0 earlier) (launchReadParams p).k=false:=by
    intro earlier before
    exact loop_active_before_tiles p.k earlier before
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,history⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart (p.k.toNat/16) allActive
  have frame (register : Register) (low : register≤32) (nonpredicate : register≠0)
      (noncounter : register≠20) : next.registers register=s.registers register:=by
    have kept:=actual_history_low_register_frame p profile initial e consistent.1 complete w constraints
      thread 75 (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart
      register low nonpredicate noncounter (p.k.toNat/16) allActive
    rw [runNext] at kept
    exact kept
  have nextOutput : OutputAddressRegisters p thread p.n p.c next:=
    ⟨(frame 7 (by decide) (by decide) (by decide)).trans startOutput.lane,
     (frame 31 (by decide) (by decide) (by decide)).trans startOutput.row,
     (frame 32 (by decide) (by decide) (by decide)).trans startOutput.column,
     (frame 2 (by decide) (by decide) (by decide)).trans startOutput.columns,
     (frame 27 (by decide) (by decide) (by decide)).trans startOutput.destination⟩
  let outputEntry:=loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k
  have inactive:=loop_inactive_at_tile_count p.k pre.innerDivisible
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  have pc : outputEntry.pc=90:=by
    change (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k).pc=90
    unfold loopGuarded
    rw [inactive]
    rfl
  have status : outputEntry.status=.running:=
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).1.trans statusNext
  have guardedFrame (register : Register) (nonpredicate : register≠0) :
      outputEntry.registers register=next.registers register:=
    loop_guard_register_frame next (counterAt 0 (p.k.toNat/16)) p.k register nonpredicate
  have outputRegs : OutputAddressRegisters p thread p.n p.c outputEntry:=
    ⟨(guardedFrame 7 (by decide)).trans nextOutput.lane,
     (guardedFrame 31 (by decide)).trans nextOutput.row,
     (guardedFrame 32 (by decide)).trans nextOutput.column,
     (guardedFrame 2 (by decide)).trans nextOutput.columns,
     (guardedFrame 27 (by decide)).trans nextOutput.destination⟩
  exact ⟨outputEntry,last,runGuard,pc,status,outputRegs,
    LoopRegisters.after_guard p thread (launchReadParams p) _ _ _ last next regsNext,history⟩

theorem output_address_keeps_accumulators (p : Params) (thread : ThreadCoord (geometry p))
    (n : Word) (c : BitVec 64) (s : MachineState) (i : Fin 4) :
    (outputAddressPrefix p thread n c s 14).registers (49+i.val)=s.registers (49+i.val) := by
  fin_cases i <;> simp [outputAddressPrefix,outputAddressDst,
    MachineState.write,MachineState.advance,PTX.put]

/-- Actual output-address computation, retaining the same unknown mathematical
accumulator until memory-value/publication reasoning identifies its value. -/
theorem consistent_active_output_addresses (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ (storesEntry : MachineState) (last : Fin 4 → ℝ),
      runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16))=storesEntry ∧
      storesEntry.pc=104 ∧ storesEntry.status=.running ∧
      storesEntry.registers 37=some (.bits 64 (outputFirstAddress p thread p.n p.c)) ∧
      storesEntry.registers 38=some (.bits 64 (outputSecondAddress p thread p.n p.c)) ∧
      (∀ i : Fin 4,storesEntry.registers (49+i.val)=some (.real .f32 (last i))) ∧
      AccumulationHistory p profile initial e w thread 75 (fun _=>0) (p.k.toNat/16) last := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,regs,history⟩:=
    consistent_active_output_entry p profile initial a b pre e consistent complete w constraints thread active
  let storesEntry:=outputAddressPrefix p thread p.n p.c entry 14
  have run:=actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs runEntry pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  have control:=output_address_frame p thread p.n p.c entry 14 (by decide)
  have storePC : storesEntry.pc=104:=by rw [control.1,pc]
  have storeStatus : storesEntry.status=.running:=control.2.1.trans status
  have pointers:=output_address_results p thread p.n p.c entry
  refine ⟨storesEntry,last,run,storePC,storeStatus,pointers.1,pointers.2,?_,history⟩
  intro i
  exact (output_address_keeps_accumulators p thread p.n p.c entry i).trans (regs.accumulators i)

#print axioms shared_initial_output_registers
#print axioms consistent_active_output_entry
#print axioms output_address_keeps_accumulators
#print axioms consistent_active_output_addresses
end AmpereTiledMatmul.Verification
