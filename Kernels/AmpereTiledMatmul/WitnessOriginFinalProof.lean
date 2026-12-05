import Kernels.AmpereTiledMatmul.WitnessOriginHistoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem stores_instruction (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (s : MachineState) :
    ∀ count,count≤4 → (stores p c last s count).instruction=s.instruction+count := by
  intro count
  induction count with
  | zero=>intro _;rfl
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    simp only [stores,within,↓reduceDIte]
    change (stores p c last s count).instruction+1=s.instruction+(count+1)
    rw [ih (by omega)]
    omega

theorem stores_native_origins (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (s : MachineState) :
    ∀ count,count≤4 →
      nativeOrigins (stores p c last s count).events=
        nativeOrigins s.events++plainOrigins ((geometry p).threadId c.thread) s.instruction count := by
  intro count
  induction count with
  | zero=>intro _;simp [stores,plainOrigins]
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    simp only [stores,within,↓reduceDIte,store_next_native_origins,ih (by omega),
      stores_instruction p c last s count (by omega)]
    rw [plain_origins_succ]
    simp only [List.append_assoc]

theorem actual_final_native_origins (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    nativeOrigins (runState p profile c.thread (chosenOracle p c tail) (96+15*(p.k.toNat/16))).events=
      activeNativeOrigins ((geometry p).threadId c.thread) (p.k.toNat/16) := by
  obtain ⟨state,runBoundary,boundary⟩:=actual_full_k_history p profile c tail
  let count:=p.k.toNat/16
  have boundaryProjection:=actual_full_k_native_origins p profile c tail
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
  have guardProjection : nativeOrigins guarded.events=(plainOrigins ((geometry p).threadId c.thread) 0 7++loopNativeOrigins ((geometry p).threadId c.thread) count):=by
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
  have addressProjection : nativeOrigins beforeStores.events=(plainOrigins ((geometry p).threadId c.thread) 0 7++loopNativeOrigins ((geometry p).threadId c.thread) count):=by
    rw [addressesFrame.2.2.2.2]
    exact guardProjection
  have addressesStatus : beforeStores.status=.running:=addressesFrame.2.1.trans guardStatus
  have pointers:=output_address_results p c.thread p.n p.c guarded
  have accumulators (i : Fin 4) : beforeStores.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p c.thread p.n p.c guarded i).trans (guardRegisters.accumulators i)

  have addressesClock : beforeStores.instruction=92+15*count:=by
    rw [addressesFrame.2.2.2.1,guardFrame.2.2.1,boundary.clock]
    omega
  obtain ⟨retRun,_⟩:=actual_stores_ret p profile c (chosenOracle p c tail)
    (91+15*count) beforeStores last addressesRunHere addressesPC addressesStatus pointers.1 pointers.2 accumulators
  have time : 91+15*count+5=96+15*count:=by omega
  rw [time] at retRun
  change nativeOrigins (runState p profile c.thread (chosenOracle p c tail) (96+15*count)).events=
    activeNativeOrigins ((geometry p).threadId c.thread) count
  rw [retRun,exit_native_origins,stores_native_origins p c last beforeStores 4 (by decide),
    stores_instruction p c last beforeStores 4 (by decide),addressesClock,addressProjection]
  unfold activeNativeOrigins
  rw [plain_origins_succ ((geometry p).threadId c.thread) (92+15*count) 4]
  simp only [List.append_assoc]

theorem inactive_final_native_origins (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (tail : Oracle)
    (inactive : tileInactive p thread p.m p.n=true) :
    nativeOrigins (runState p profile thread tail 21).events=
      inactiveNativeOrigins ((geometry p).threadId thread) := by
  have frame:=dispatch_frame p thread p.m p.n (start p thread)
  have clock : (afterTileGuard p thread p.m p.n (start p thread)).instruction=21:=by
    rw [frame.2.2.2,(start_control p thread).2.2.2]
  rw [actual_inactive_exit p profile thread tail inactive,exit_native_origins,frame.2.2.1,clock,start,
    parameter_prefix_native_origins p thread (answers p) 6 (by decide)]
  simp only [inactiveNativeOrigins,plainOrigins,Nat.zero_add]
  rfl

theorem execution_thread_native_origins (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    nativeOrigins ((execution p profile initial a b pre).threadEvents thread)=
      if tileInactive p thread p.m p.n then inactiveNativeOrigins ((geometry p).threadId thread)
      else activeNativeOrigins ((geometry p).threadId thread) (p.k.toNat/16) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    have actual:=actual_final_native_origins p profile c defaultTail
    simpa only [execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
      active,↓reduceDIte,↓reduceIte,Bool.false_eq_true,c,runState] using actual
  | true=>
    have actual:=inactive_final_native_origins p profile thread defaultTail active
    simpa only [execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
      active,Bool.true_eq_false,↓reduceDIte,↓reduceIte,runState] using actual

#print axioms actual_final_native_origins
#print axioms inactive_final_native_origins
#print axioms execution_thread_native_origins
end AmpereTiledMatmul.Witness
