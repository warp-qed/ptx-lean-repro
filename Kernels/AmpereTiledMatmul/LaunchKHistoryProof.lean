import Kernels.AmpereTiledMatmul.DirectLaunchControlProof
import Kernels.AmpereTiledMatmul.KLoopBoundsProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- The actual initialization instructions preserve all six launch registers. -/
theorem shared_initial_keeps_parameters (p : Params) (thread : ThreadCoord (geometry p))
    (m n k : Word) (a b : BitVec 64) (s : MachineState)
    (active : tileInactive p thread m n=false) (slot : ParameterSlot) :
    (sharedInitPrefix p thread m n k a b s 29).registers (slotDst slot)=
      s.registers (slotDst slot) := by
  have keep:=coordinates_keep_parameters p thread m n s slot
  fin_cases slot <;>
    simpa [sharedInitPrefix,sharedInitDst,copyPointerPrefix,copyPointerDst,
      tileAddressPrefix,tileAddressDst,afterTileGuard,afterTileCompare,
      active,slotDst,MachineState.write,MachineState.advance,PTX.put] using keep

/-- A complete active thread reaches the original loop entry with actual
launch-derived pointers and zero accumulators. No memory-law enablement is
assumed; fixed inputs are read directly from the launch parameter image. -/
theorem consistent_active_loop_entry (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ s : MachineState,
      runState p profile thread (e.execution.oracle thread) 75=s ∧
      s.pc=75 ∧ s.status=.running ∧
      LoopRegisters p thread (launchReadParams p)
        (aCopySource p thread p.n p.k p.a)
        (bCopySource p thread p.n p.k p.b) 0 (fun _=>0) s := by
  have paths:=consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread
  have entry : runState p profile thread (e.execution.oracle thread) 75=
      sharedInitPrefix p thread p.m p.n p.k p.a p.b
        (runState p profile thread (e.execution.oracle thread) 6) 29 := by
    rcases paths with inactive | entered
    · rw [active] at inactive
      cases inactive.1
    · exact entered.2
  let s6:=runState p profile thread (e.execution.oracle thread) 6
  let s:=sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29
  obtain ⟨pc6,status6,_,_,_⟩:=complete_parameter_prefix p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) 6 (by decide)
  have tileFrame:=tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)
  have copyFrame:=copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)
  have sharedFrame:=shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)
  have pcGuard:=(active_dispatch_pc p thread p.m p.n s6 pc6 active)
  have pc : s.pc=75:=by
    change (sharedInitPrefix p thread p.m p.n p.k p.a p.b s6 29).pc=75
    rw [sharedFrame.1,copyFrame.1,tileFrame.1,pcGuard]
  have status : s.status=.running:=
    sharedFrame.2.1.trans (copyFrame.2.1.trans (tileFrame.2.1.trans status6))
  have parameter (slot : ParameterSlot) :
      s.registers (slotDst slot)=some ((launchReadParams p).value slot) := by
    have keep:=shared_initial_keeps_parameters p thread p.m p.n p.k p.a p.b s6 active slot
    have recovered:=consistent_parameter_registers p profile initial a b pre e consistent complete thread slot
    have valueEq:=keep.trans recovered
    fin_cases slot <;>
      simpa [launchReadParams,ReadParams.value,expectedParameterValue] using valueEq
  have kreg : s6.registers 3=some (.bits 32 p.k):=by
    simpa [expectedParameterValue,slotDst,s6] using
      consistent_parameter_registers p profile initial a b pre e consistent complete thread 5
  have initialRegs:=initialized_loop_registers p thread p.m p.n p.k p.a p.b s6 kreg active
  exact ⟨s,entry,pc,status,LoopRegisters.initial p thread (launchReadParams p) s initialRegs parameter⟩

/-- Full K/16 actual MMA history under the original Pre, for any one fixed
same-graph constraint witness. Includes K=0. Matrix input values are NOT
asserted here; those require publication, no-mixed and reads-from proofs. -/
theorem consistent_active_full_k_history (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ (next : MachineState) (last : Fin 4 → ℝ),
      runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))=next ∧
      next.pc=75 ∧ next.status=.running ∧
      LoopRegisters p thread (launchReadParams p)
        (pointerAt (aCopySource p thread p.n p.k p.a) (p.k.toNat/16))
        (pointerAt (bCopySource p thread p.n p.k p.b) (p.k.toNat/16))
        (counterAt 0 (p.k.toNat/16)) last next ∧
      AccumulationHistory p profile initial e w thread 75 (fun _=>0) (p.k.toNat/16) last ∧
      loopInactive (counterAt 0 (p.k.toNat/16)) p.k=true := by
  obtain ⟨s,runStart,pc,status,regs⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,history⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs
      (p.k.toNat/16) (by
        intro earlier before
        exact loop_active_before_tiles p.k earlier before)
  exact ⟨next,last,runNext,pcNext,statusNext,regsNext,history,
    loop_inactive_at_tile_count p.k pre.innerDivisible⟩

#print axioms shared_initial_keeps_parameters
#print axioms consistent_active_loop_entry
#print axioms consistent_active_full_k_history


/-- The actual final loop guard transfers to the original output-address
block, preserving the accumulator reached by the same MMA history. -/
theorem consistent_active_k_loop_exit (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ (outputEntry : MachineState) (last : Fin 4 → ℝ),
      runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))=outputEntry ∧
      outputEntry.pc=90 ∧ outputEntry.status=.running ∧
      LoopRegisters p thread (launchReadParams p)
        (pointerAt (aCopySource p thread p.n p.k p.a) (p.k.toNat/16))
        (pointerAt (bCopySource p thread p.n p.k p.b) (p.k.toNat/16))
        (counterAt 0 (p.k.toNat/16)) last outputEntry ∧
      AccumulationHistory p profile initial e w thread 75 (fun _=>0) (p.k.toNat/16) last ∧
      77+15*(p.k.toNat/16)<e.execution.steps thread := by
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,history,inactive⟩:=
    consistent_active_full_k_history p profile initial a b pre e consistent complete w constraints thread active
  let outputEntry:=loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have runEntry : runState p profile thread (e.execution.oracle thread)
      (77+15*(p.k.toNat/16))=outputEntry := by
    have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
    rw [time] at runGuard
    exact runGuard
  have pc : outputEntry.pc=90:=by
    change (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k).pc=90
    unfold loopGuarded
    rw [inactive]
    rfl
  have status : outputEntry.status=.running:=
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).1.trans statusNext
  have regs : LoopRegisters p thread (launchReadParams p)
      (pointerAt (aCopySource p thread p.n p.k p.a) (p.k.toNat/16))
      (pointerAt (bCopySource p thread p.n p.k p.b) (p.k.toNat/16))
      (counterAt 0 (p.k.toNat/16)) last outputEntry:=
    LoopRegisters.after_guard p thread (launchReadParams p) _ _ _ last next regsNext
  have stillRunning : (runState p profile thread (e.execution.oracle thread)
      (77+15*(p.k.toNat/16))).status=.running:=by rw [runEntry];exact status
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile
    (memory p) (e.execution.oracle thread) (e.execution.steps thread)
    (77+15*(p.k.toNat/16)) (complete thread) stillRunning
  exact ⟨outputEntry,last,runEntry,pc,status,regs,history,before⟩

/-- All complete threads choose either the original inactive exit or the
original active full-K path, with one externally fixed same-graph witness. -/
theorem consistent_complete_launch_control (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p)) :
    (tileInactive p thread p.m p.n=true ∧
      runState p profile thread (e.execution.oracle thread) 21=exitResult p thread
        (afterTileGuard p thread p.m p.n (runState p profile thread (e.execution.oracle thread) 6))) ∨
    (tileInactive p thread p.m p.n=false ∧
      ∃ (outputEntry : MachineState) (last : Fin 4 → ℝ),
        runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))=outputEntry ∧
        outputEntry.pc=90 ∧ outputEntry.status=.running ∧
        LoopRegisters p thread (launchReadParams p)
          (pointerAt (aCopySource p thread p.n p.k p.a) (p.k.toNat/16))
          (pointerAt (bCopySource p thread p.n p.k p.b) (p.k.toNat/16))
          (counterAt 0 (p.k.toNat/16)) last outputEntry ∧
        AccumulationHistory p profile initial e w thread 75 (fun _=>0) (p.k.toNat/16) last ∧
        77+15*(p.k.toNat/16)<e.execution.steps thread) := by
  rcases consistent_actual_loop_entry_or_inactive_exit p profile initial a b pre e consistent complete thread with
    inactive | entered
  · exact Or.inl inactive
  · exact Or.inr ⟨entered.1,
      consistent_active_k_loop_exit p profile initial a b pre e consistent complete w constraints thread entered.1⟩

#print axioms consistent_active_k_loop_exit
#print axioms consistent_complete_launch_control

end AmpereTiledMatmul.Verification
