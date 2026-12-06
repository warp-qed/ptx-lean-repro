import Kernels.HopperMatmulParam.InitializationFenceEventsProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual initial fence protects accumulators throughout every source
loop iteration. No "no access" assumption is added to the theorem inputs. -/
theorem compute_no_post_fence_accumulator_touch (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ExecutionCandidate (kernel p profile initial)) (admitted : KernelAdmitted (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (entry : EntrySnapshot p initial profile thread (e.oracle thread))
    (start : Nat) (counter : BitVec 32) (loopEntry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.oracle thread) counter loopEntry)
    (run : ComputeRun profile thread (e.oracle thread) start snapshot)
    (pc : loopEntry.pc=24) (running : loopEntry.status=.running)
    (afterEntry : prefillSteps p thread+6≤ start) (element : Fin 4) :
    e.noOrdinaryRegisterTouch ((geometry p).threadId thread)
      (initializationFencePoint p thread entry.prefill).instruction
      (descriptorPrefix counter snapshot.waited 5).instruction (30+element.val) := by
  let inputIndex:=start+8+snapshot.polls+5
  obtain ⟨inputPC,inputStatus⟩:=snapshot.input_control pc
  have inputClock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial)
    (e.oracle thread) admitted.instructions inputIndex (by
      change (runState p profile initial thread (e.oracle thread) inputIndex).status=.running
      rw [run.inputRun];exact inputStatus.trans running)
  change (runState p profile initial thread (e.oracle thread) inputIndex).instruction=inputIndex+1 at inputClock
  rw [run.inputRun] at inputClock
  have inputSourcePC : (runState p profile initial thread (e.oracle thread) inputIndex).pc=39 := by
    rw [run.inputRun];exact inputPC
  have fenceClock:=entry_fence_instruction p profile initial e admitted thread entry
  intro dynamic lower upper
  rintro ⟨coord,sameThread,touch⟩
  have coordEq : coord=thread := (geometry p).threadId_injective sameThread
  subst coord
  have noTouch (index : Nat) (use : InstructionRegisterUse)
      (found : e.registerUseAt thread index=some use) (clock : use.dynamicInstruction=dynamic) :
      30+element.val∉use.ordinaryFootprint.reads ∧ 30+element.val∉use.ordinaryFootprint.writes := by
    have useClock:=e.registerUseAt_instruction admitted.instructions thread index use found
    obtain ⟨before,active,instruction,fetch,usePC,footprint⟩:=e.registerUseAt_source thread index use found
    have indexLower : prefillSteps p thread+6≤ index := by omega
    have indexUpper : index≤ inputIndex := by omega
    obtain ⟨regionLower,regionUpper⟩:=issue_prefix_pc_region p profile initial e admitted thread entry
      inputIndex index inputSourcePC indexLower indexUpper
    have bound : (runState p profile initial thread (e.oracle thread) index).pc<68 := by
      have b: (runState p profile initial thread (e.oracle thread) index).pc<program.length :=
        (List.getElem?_eq_some_iff.mp fetch).1
      exact b
    have noReadWrite:=loop_region_no_ordinary_accumulator_touch
      ⟨(runState p profile initial thread (e.oracle thread) index).pc,bound⟩ element instruction
      (runState p profile initial thread (e.oracle thread) index) fetch (by
        change 23≤ (runState p profile initial thread (e.oracle thread) index).pc
        omega) regionUpper
    rw [footprint]
    exact noReadWrite
  rcases touch with read | write
  · obtain ⟨index,use,found,clock,member⟩:=read
    exact (noTouch index use found clock).1 member
  · obtain ⟨index,use,found,clock,member⟩:=write
    exact (noTouch index use found clock).2 member

#print axioms compute_no_post_fence_accumulator_touch
end HopperMatmulParam
