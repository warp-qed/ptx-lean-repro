import Kernels.HopperMatmul.DescriptorBootstrapEarlyControlEntryProof
import Kernels.HopperMatmul.DescriptorBootstrapCtaTraceProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem early_control_poll (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) (property : EarlyControlState cut state) :
    EarlyControlState cut (pollResult p thread counter success state):=by
  intro event member point kind equal blocked
  rw [equal] at member
  have old : (⟨.program point,kind⟩:Event SymbolicByte)∈state.events:=by
    cases kind <;> simp [forbiddenControlKind] at blocked
    all_goals cases success <;> simpa [pollResult,waitResult,MachineState.advance,MachineState.write] using member
  exact property _ old point kind rfl blocked

theorem early_control_wait_trace (cut : Nat) {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    EarlyControlState cut entry → EarlyControlState cut final:=by
  induction trace with
  | success state answer=>intro property;exact early_control_poll cut p thread counter true state property
  | retry state count final answer tail ih=>intro property;exact ih (early_control_poll cut p thread counter false state property)

theorem early_control_computed_controls (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (lower : cut ≤ issued.instruction) (property : EarlyControlState cut issued) :
    EarlyControlState cut (computedState p thread issued):=by
  have commit : EarlyControlState cut (afterCommit p thread issued):=by
    change EarlyControlState cut (issued.emitKinds (geometry p) thread [_ , _])
    apply early_control_emit_kinds cut p thread issued _ property
    intro kind member blocked
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> cases blocked
  have wait : EarlyControlState cut (afterWaitGroup p thread (afterCommit p thread issued)):=by
    change EarlyControlState cut ((afterCommit p thread issued).emitKinds (geometry p) thread [_,_])
    apply early_control_emit_kinds cut p thread _ _ commit
    intro kind member blocked
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · cases blocked
    · change cut ≤ issued.instruction+1
      omega
  change EarlyControlState cut ((afterWaitGroup p thread (afterCommit p thread issued)).emitKinds
    (geometry p) thread [_,_])
  apply early_control_emit_kinds cut p thread _ _ wait
  intro kind member blocked
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> cases blocked

theorem compute_early_control (cut : Nat) {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry) (lower : cut ≤ snapshot.issued.instruction)
    (property : EarlyControlState cut entry) : EarlyControlState cut snapshot.final:=by
  have stageProperty:=early_control_of_events_equal cut entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 property
  have waitProperty:=early_control_wait_trace cut snapshot.trace stageProperty
  have inputProperty:=early_control_of_events_equal cut snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitProperty
  have issuedProperty:=early_control_after_multiply cut p thread O _ _ snapshot.data inputProperty snapshot.valid
  exact early_control_computed_controls cut p thread snapshot.issued lower issuedProperty

theorem iteration_early_control_inactive (cut : Nat)
    {p : Params} {profile : MachineProfile} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {index : Nat} {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (inactive : (refillFlag counter tripCount && producer)=false)
    (lower : cut ≤ snapshot.computed.issued.instruction) (before : EarlyControlState cut entry) :
    EarlyControlState cut snapshot.final:=by
  have computed:=compute_early_control cut snapshot.computed lower before
  have refilledEvents : snapshot.refilled.events=snapshot.computed.final.events:=by
    rcases snapshot.refillData with ⟨active,rest⟩ | ⟨unused,equal⟩
    · rw [inactive] at active
      cases active
    · rw [equal]
      cases flag : refillFlag counter tripCount <;> cases producer <;>
        simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,
          refillAdd,flag,MachineState.advance,MachineState.write]
  have refilled:=early_control_of_events_equal cut snapshot.computed.final snapshot.refilled refilledEvents computed
  apply early_control_of_events_equal cut snapshot.refilled _ _ refilled
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,MachineState.advance,MachineState.write]

theorem early_control_write_result (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (property : EarlyControlState cut state) :
    EarlyControlState cut (RealMemory.writeResult (geometry p) thread state access):=by
  intro event member point kind equal blocked
  rw [equal] at member
  have old : (⟨.program point,kind⟩:Event SymbolicByte)∈state.events:=by
    cases kind <;> simp [forbiddenControlKind] at blocked
    all_goals simpa [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
  exact property _ old point kind rfl blocked

theorem store_early_control (cut : Nat) {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) : EarlyControlState cut entry → EarlyControlState cut final:=by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>intro property;exact early_control_write_result cut p thread _ access (ih property)

theorem early_control_exit (cut : Nat) (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : EarlyControlState cut state) : EarlyControlState cut (exitState p thread state):=by
  intro event member point kind equal blocked
  rw [equal] at member
  have old : (⟨.program point,kind⟩:Event SymbolicByte)∈state.events:=by
    cases kind <;> simp [forbiddenControlKind] at blocked
    all_goals simpa [exitState,MachineState.advance] using member
  exact property _ old point kind rfl blocked

/-- Uniform clock19 separates the actual initial copies (through18) from
all source group waits and ordinary fences. This is derived for all actual
threads, without changing their step counts, descriptors or protocols. -/
theorem ThreadExecutionEvidence.early_control {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    EarlyControlState 19 (runState params profile thread O steps):=by
  have complete : (runState params profile thread O steps).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,actual⟩:=complete_entry params profile thread O steps complete
  have parameters:=complete_parameter_early_control 19 params profile thread O steps complete 4 (by decide)
  have before:=early_control_prefill_entry 19 params thread _ parameters
  have prefill:=early_control_prefill 19 entry.prefillData before
  have ready:=early_control_loop_ready 19 params thread _ prefill
  have entryEq : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  change EarlyControlState 19 entry.ready at ready
  rw [entryEq] at ready
  have inactive : ∀ producer : Bool,(refillFlag 0 params.slices && producer)=false ∧
      (refillFlag 1 params.slices && producer)=false:=by decide
  have clocks:=trace.cta_clocks
  have first:=iteration_early_control_inactive 19 trace.first (inactive _).1 (by omega) ready
  have second:=iteration_early_control_inactive 19 trace.second (inactive _).2 (by omega) first
  have address:=early_control_of_events_equal 19 trace.second.final
    (outputPrefix (threadWord params thread) params.c trace.second.final 9)
    (output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2 second
  have written:=store_early_control 19 trace.output.trace address
  have final:=early_control_exit 19 params thread trace.output.written written
  rw [trace.completedRun]
  exact final

#print axioms early_control_poll
#print axioms early_control_wait_trace
#print axioms early_control_computed_controls
#print axioms compute_early_control
#print axioms iteration_early_control_inactive
#print axioms early_control_write_result
#print axioms store_early_control
#print axioms early_control_exit
#print axioms ThreadExecutionEvidence.early_control
end HopperMatmul.DescriptorBootstrap
