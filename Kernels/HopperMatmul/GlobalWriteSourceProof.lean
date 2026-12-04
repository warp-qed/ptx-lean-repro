import Kernels.HopperMatmul.SharedWriteLoopProof
import Kernels.HopperMatmul.ParameterPrefixValueProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A global write cannot come from the shared-only input prefix. Every
global write in an actual store trace is exactly one of its source stores,
with its real access constructor, value and instruction clock. -/
theorem StoreTrace.global_write_source {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final)
    (shared : StateSharedWrites entry) :
    ∀ event operation access,event∈final.events → event.memory?=some operation →
      operation.write=some access → (∃ device,access.footprint.space=.global device) →
      ∃ element : Fin 4,element.val<count ∧
        MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
          (pointer+BitVec.ofNat 64 (outputDelta element))
          ⟨4,by decide,realBytes .f32 (values element)⟩ 4=.ok access ∧
        event=⟨.program ⟨(geometry p).threadId thread,entry.instruction+element.val,0,0⟩,
          .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ := by
  induction trace with
  | empty=>
    intro event operation access member eventMemory write global
    have space:=shared event operation access member eventMemory write
    obtain ⟨device,equal⟩:=global
    rw [equal] at space
    cases space
  | @write count state tail bound output valid ih=>
    intro event operation access member eventMemory write global
    change event∈state.events++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · obtain ⟨element,before,made,equal⟩:=ih event operation access old eventMemory write global
      exact ⟨element,by omega,made,equal⟩
    · have equal:=List.mem_singleton.mp fresh
      subst event
      cases eventMemory
      cases write
      refine ⟨⟨count,bound⟩,Nat.lt_succ_self _,valid,?_⟩
      have frame:=tail.frame
      simpa only [frame.2.2.2.1]

/-- Exact whole-source global write provenance, with no original-input or
memory-law premise. The actual output base may still be an arbitrary Oracle
answer at this stage. -/
theorem RawExecutionSnapshot.global_write_source {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈snapshot.output.final.events)
    (eventMemory : event.memory?=some operation) (write : operation.write=some access)
    (global : ∃ device,access.footprint.space=.global device) :
    ∃ element : Fin 4,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
        ((snapshot.entry.output+outputOffset (threadWord p thread))+BitVec.ofNat 64 (outputDelta element))
        ⟨4,by decide,realBytes .f32 (snapshot.values element)⟩ 4=.ok access ∧
      event=⟨.program ⟨(geometry p).threadId thread,
        (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9).instruction+element.val,0,0⟩,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩⟩ := by
  have sharedPrefix : StateSharedWrites
      (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9) :=
    shared_writes_of_events_equal snapshot.loopFinal _
      (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
      (snapshot.loop_shared_writes complete)
  have inWritten : event∈snapshot.output.written.events := by
    change event∈snapshot.output.written.events++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · exact old
    · have equal:=List.mem_singleton.mp fresh
      subst event
      cases eventMemory
  obtain ⟨element,before,made,equal⟩:=snapshot.output.trace.global_write_source sharedPrefix
    event operation access inWritten eventMemory write global
  exact ⟨element,made,equal⟩

#print axioms StoreTrace.global_write_source
#print axioms RawExecutionSnapshot.global_write_source
end HopperMatmul
