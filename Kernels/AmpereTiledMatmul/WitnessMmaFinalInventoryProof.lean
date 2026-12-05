import Kernels.AmpereTiledMatmul.WitnessMmaHistoryInventoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem stores_mma_points (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ)
    (s : MachineState) (old : MmaPointsIn p c.thread 75 (p.k.toNat/16) s) :
    ∀ count,count≤4 → MmaPointsIn p c.thread 75 (p.k.toNat/16) (stores p c last s count) := by
  intro count
  induction count with
  | zero=>intro _;exact old
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    simp only [stores,within,↓reduceDIte]
    exact mma_points_store p c.thread 75 (p.k.toNat/16) _
      (outputAccess p c last ⟨count,within⟩) (ih (by omega))

/-- The complete constructed active thread has no additional MMA beyond its
original K slices, including its real output stores and ret. -/
theorem actual_final_mma_points (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    MmaPointsIn p c.thread 75 (p.k.toNat/16)
      (runState p profile c.thread (chosenOracle p c tail) (96+15*(p.k.toNat/16))) := by
  obtain ⟨state,runBoundary,boundary⟩:=actual_full_k_history p profile c tail
  let count:=p.k.toNat/16
  have boundaryPoints:=actual_full_k_mma_points p profile c tail
  rw [runBoundary] at boundaryPoints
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
  have guardPoints:=mma_points_events_eq p c.thread 75 count state guarded boundaryPoints guardFrame.2.2.2.1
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
  have addressPoints:=mma_points_events_eq p c.thread 75 count guarded beforeStores guardPoints addressesFrame.2.2.2.2
  have addressesStatus : beforeStores.status=.running:=addressesFrame.2.1.trans guardStatus
  have pointers:=output_address_results p c.thread p.n p.c guarded
  have accumulators (i : Fin 4) : beforeStores.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p c.thread p.n p.c guarded i).trans (guardRegisters.accumulators i)
  have storePoints:=stores_mma_points p c last beforeStores addressPoints 4 (by decide)
  obtain ⟨retRun,_⟩:=actual_stores_ret p profile c (chosenOracle p c tail)
    (91+15*count) beforeStores last addressesRunHere addressesPC addressesStatus pointers.1 pointers.2 accumulators
  have time : 91+15*count+5=96+15*count:=by omega
  rw [time] at retRun
  change MmaPointsIn p c.thread 75 count (runState p profile c.thread (chosenOracle p c tail) (96+15*count))
  rw [retRun]
  exact mma_points_exit p c.thread 75 count _ storePoints


theorem inactive_final_no_mma (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    NoMmaEvents p thread (runState p profile thread tail 21) := by
  rw [actual_inactive_exit p profile thread tail inactive]
  apply no_mma_exit
  exact no_mma_events_eq p thread _ _
    (parameter_prefix_no_mma p thread (answers p) 6 (by decide))
    (dispatch_frame p thread p.m p.n (start p thread)).2.2.1

#print axioms stores_mma_points
#print axioms actual_final_mma_points
#print axioms inactive_final_no_mma
end AmpereTiledMatmul.Witness
