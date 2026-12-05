import Kernels.AmpereTiledMatmul.WitnessBarrierHistoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem stores_barrier_records (returning : Bool) (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (s : MachineState) :
    ∀ count,count≤4 → barrierRecords returning (stores p c last s count).events=barrierRecords returning s.events := by
  intro count
  induction count with
  | zero=>intro _;rfl
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    simp only [stores,within,↓reduceDIte,store_next_barrier_records returning]
    exact ih (by omega)

theorem actual_final_barrier_records (returning : Bool) (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    barrierRecords returning (runState p profile c.thread (chosenOracle p c tail) (96+15*(p.k.toNat/16))).events=
      sourceBarrierRecords returning p c.thread (p.k.toNat/16) := by
  obtain ⟨state,runBoundary,boundary⟩:=actual_full_k_history p profile c tail
  let count:=p.k.toNat/16
  have boundaryProjection:=actual_full_k_barrier_records returning p profile c tail
  rw [runBoundary] at boundaryProjection
  let last:=partialProduct p c.initial c.a c.b c.pre c.thread c.active count
  let guarded:=loopGuarded state (counterAt 0 count) p.k
  have inactive:=loop_inactive_at_tile_count p.k c.pre.innerDivisible
  have guardFrame:=loop_guard_control state (counterAt 0 count) p.k
  have guardRun:=loop_guard_at_visit p profile c.thread (chosenOracle p c tail)
    (75+15*count) (inputs p) _ _ (counterAt 0 count) last state
    boundary.registers runBoundary boundary.pc boundary.status
  have guardRunHere : runState p profile c.thread (chosenOracle p c tail) (77+15*count)=guarded:=by
    have time : 75+15*count+2=77+15*count:=by omega
    simpa only [time,inputs,launchReadParams] using guardRun
  have guardPC : guarded.pc=90:=by
    change (loopGuarded state (counterAt 0 count) p.k).pc=90
    unfold loopGuarded
    rw [inactive]
    rfl
  have guardStatus : guarded.status=.running:=guardFrame.1.trans boundary.status
  have guardKeep (register : Register) (nonzero : register≠0) :
      guarded.registers register=state.registers register:=
    loop_guard_register_frame state (counterAt 0 count) p.k register nonzero
  have guardOutput : OutputAddressRegisters p c.thread p.n p.c guarded:=
    ⟨(guardKeep 7 (by decide)).trans boundary.output.lane,
     (guardKeep 31 (by decide)).trans boundary.output.row,
     (guardKeep 32 (by decide)).trans boundary.output.column,
     (guardKeep 2 (by decide)).trans boundary.output.columns,
     (guardKeep 27 (by decide)).trans boundary.output.destination⟩
  have guardProjection : barrierRecords returning guarded.events=sourceBarrierRecords returning p c.thread count:=by
    rw [guardFrame.2.2.2.1]
    exact boundaryProjection
  have guardRegisters:=LoopRegisters.after_guard p c.thread (inputs p) _ _ (counterAt 0 count)
    last state boundary.registers
  let beforeStores:=outputAddressPrefix p c.thread p.n p.c guarded 14
  have addressesRun:=actual_output_addresses p profile c.thread (chosenOracle p c tail)
    (77+15*count) p.n p.c guarded guardOutput guardRunHere guardPC guardStatus 14 (by decide)
  have addressesRunHere : runState p profile c.thread (chosenOracle p c tail) (91+15*count)=beforeStores:=by
    have time : 77+15*count+14=91+15*count:=by omega
    simpa only [time] using addressesRun
  have addressesFrame:=output_address_frame p c.thread p.n p.c guarded 14 (by decide)
  have addressesPC : beforeStores.pc=104:=by
    have first:=addressesFrame.1
    change beforeStores.pc=guarded.pc+14 at first
    omega
  have addressProjection : barrierRecords returning beforeStores.events=sourceBarrierRecords returning p c.thread count:=by
    rw [addressesFrame.2.2.2.2]
    exact guardProjection
  have addressesStatus : beforeStores.status=.running:=addressesFrame.2.1.trans guardStatus
  have pointers:=output_address_results p c.thread p.n p.c guarded
  have accumulators (i : Fin 4) : beforeStores.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p c.thread p.n p.c guarded i).trans (guardRegisters.accumulators i)
  have storesProjection : barrierRecords returning (stores p c last beforeStores 4).events=sourceBarrierRecords returning p c.thread count:=
    (stores_barrier_records returning p c last beforeStores 4 (by decide)).trans addressProjection
  obtain ⟨retRun,_⟩:=actual_stores_ret p profile c (chosenOracle p c tail)
    (91+15*count) beforeStores last addressesRunHere addressesPC addressesStatus pointers.1 pointers.2 accumulators
  have time : 91+15*count+5=96+15*count:=by omega
  rw [time] at retRun
  change barrierRecords returning (runState p profile c.thread (chosenOracle p c tail) (96+15*count)).events=sourceBarrierRecords returning p c.thread count
  rw [retRun,exit_barrier_records returning]
  exact storesProjection


theorem execution_thread_barrier_records (returning : Bool) (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    barrierRecords returning ((execution p profile initial a b pre).threadEvents thread)=
      if tileInactive p thread p.m p.n then [] else sourceBarrierRecords returning p thread (p.k.toNat/16) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    have actual:=actual_final_barrier_records returning p profile c defaultTail
    simpa only [execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
      active,↓reduceDIte,↓reduceIte,Bool.false_eq_true,c,runState] using actual
  | true=>
    have actual:=inactive_final_barrier_records returning p profile thread defaultTail active
    simpa only [execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
      active,Bool.true_eq_false,↓reduceDIte,↓reduceIte,runState] using actual

#print axioms actual_final_barrier_records
#print axioms execution_thread_barrier_records
end AmpereTiledMatmul.Witness
