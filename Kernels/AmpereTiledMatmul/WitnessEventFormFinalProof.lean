import Kernels.AmpereTiledMatmul.WitnessEventFormHistoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem stores_source_events (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ)
    (s : MachineState) (old : SourceEvents s.events) :
    ∀ count,count≤4 → SourceEvents (stores p c last s count).events := by
  intro count
  induction count with
  | zero=>intro _;exact old
  | succ count ih=>
    intro bound
    have within : count<4:=by omega
    simp only [stores,within,↓reduceDIte]
    exact store_next_source_events p c.thread (stores p c last s count)
      (outputAccess p c last ⟨count,within⟩) (ih (by omega))

theorem actual_final_source_events (p : Params) (profile : MachineProfile)
    (c : ActiveInput p) (tail : Oracle) :
    SourceEvents (runState p profile c.thread (chosenOracle p c tail) (96+15*(p.k.toNat/16))).events := by
  obtain ⟨state,runBoundary,boundary⟩:=actual_full_k_history p profile c tail
  let count:=p.k.toNat/16
  have boundaryProjection:=actual_full_k_source_events p profile c tail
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
  have guardProjection : SourceEvents guarded.events:=by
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
  have addressProjection : SourceEvents beforeStores.events:=by
    rw [addressesFrame.2.2.2.2]
    exact guardProjection
  have addressesStatus : beforeStores.status=.running:=addressesFrame.2.1.trans guardStatus
  have pointers:=output_address_results p c.thread p.n p.c guarded
  have accumulators (i : Fin 4) : beforeStores.registers (49+i.val)=some (.real .f32 (last i)):=
    (output_address_keeps_accumulators p c.thread p.n p.c guarded i).trans (guardRegisters.accumulators i)

  obtain ⟨retRun,_⟩:=actual_stores_ret p profile c (chosenOracle p c tail)
    (91+15*count) beforeStores last addressesRunHere addressesPC addressesStatus pointers.1 pointers.2 accumulators
  have time : 91+15*count+5=96+15*count:=by omega
  rw [time] at retRun
  change SourceEvents (runState p profile c.thread (chosenOracle p c tail) (96+15*count)).events
  rw [retRun]
  exact exit_source_events p c.thread (stores p c last beforeStores 4)
    (stores_source_events p c last beforeStores addressProjection 4 (by decide))

theorem execution_thread_source_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    SourceEvents ((execution p profile initial a b pre).threadEvents thread) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
    have actual:=actual_final_source_events p profile c defaultTail
    simpa only [execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
      active,↓reduceDIte,↓reduceIte,Bool.false_eq_true,c,runState] using actual
  | true=>
    have actual:=inactive_final_source_events p profile thread defaultTail active
    simpa only [execution,ExecutionCandidate.threadEvents,ExecutionCandidate.finalState,kernel,
      active,Bool.true_eq_false,↓reduceDIte,↓reduceIte,runState] using actual

theorem observed_source_events (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    SourceEvents (observed p profile initial a b pre).events := by
  let e:=observed p profile initial a b pre
  have native : SourceEvents e.execution.events:=by
    intro event member
    obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    exact execution_thread_source_events p profile initial a b pre thread event inThread
  have head : SourceEvents [⟨.boundary p.launch,.boundary .kernelStart⟩]:=by
    simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]
  have tail : SourceEvents [⟨.boundary p.launch,.boundary .kernelEnd⟩]:=by
    simp [SourceEvents,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease]
  have observers : SourceEvents e.observerEvents:=by
    intro event member
    obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
    simp [observerEvent,SourceEventForm,sourceEventKind,sourceAsyncMemoryForm,Event.ownershipOK,Event.memory?,Event.hasRelease,
      EventOrigin.participant]
  change SourceEvents ([⟨.boundary p.launch,.boundary .kernelStart⟩]++e.execution.events++
    [⟨.boundary p.launch,.boundary .kernelEnd⟩]++e.observerEvents)
  exact (source_events_append _ _).mpr
    ⟨(source_events_append _ _).mpr ⟨(source_events_append _ _).mpr ⟨head,native⟩,tail⟩,observers⟩

theorem observed_event_form (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (found : ((observed p profile initial a b pre).toGraph rf co sc).event? id=some event) :
    SourceEventForm event :=
  observed_source_events p profile initial a b pre event (List.mem_iff_getElem?.mpr ⟨id,found⟩)

theorem observed_ownership (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ((observed p profile initial a b pre).toGraph rf co sc).eventOwnership := by
  intro id event found
  exact (observed_event_form p profile initial a b pre rf co sc id event found).1

#print axioms actual_final_source_events
#print axioms observed_source_events
#print axioms observed_ownership
end AmpereTiledMatmul.Witness
