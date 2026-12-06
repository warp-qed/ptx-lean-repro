import Kernels.HopperMatmulParam.FirstBarrierProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def afterFirstBarrier (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  ((firstBarrierState p thread s).emitKinds (geometry p) thread
    [.barrierArrive ⟨0,none,true⟩,.barrierReturn ⟨0,none,true⟩]).advance

def prefillEntry (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) : MachineState :=
  if producerFlag p thread then (afterFirstBarrier p thread s).advance
  else {(afterFirstBarrier p thread s).advance with pc:=18}

theorem first_barrier_predicate (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) :
    (firstBarrierState p thread s).registers 0=some (.predicate (producerFlag p thread)) := by
  cases flag : producerFlag p thread <;>
    simp [firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.write,MachineState.advance,PTX.put]

theorem first_barrier_source :
    program[10]?=some ⟨none,.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩⟩ := rfl

theorem prefill_guard_source :
    program[11]?=some ⟨some ⟨0,true⟩,.scalar (.branch 18)⟩ := rfl

theorem actual_first_barrier (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (firstBarrierState p thread s).evalOpcode (geometry p) thread profile (memory p initial) O
      (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩)=
      .ok (afterFirstBarrier p thread s) := rfl

theorem actual_prefill_guard (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (running : s.status=.running) :
    (afterFirstBarrier p thread s).step (geometry p) thread profile (memory p initial) O
      ⟨some ⟨0,true⟩,.scalar (.branch 18)⟩=prefillEntry p thread s := by
  have predicate:=first_barrier_predicate p thread s
  have hs : (afterFirstBarrier p thread s).status=.running := by
    change (firstBarrierState p thread s).status=.running
    exact (by
      cases flag : producerFlag p thread <;>
        simpa only [firstBarrierState,flag,Bool.false_eq_true,reduceIte,publishedInit,
          initialized,initResult,MachineState.advance] using (header_running p thread s).trans running)
  have hp : (afterFirstBarrier p thread s).registers 0=
      some (.predicate (producerFlag p thread)) := predicate
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,flag,MachineState.step,MachineState.predicate,hp,hs,
      MachineState.evalOpcode,MachineState.evalScalar,pure,Except.pure]

theorem run_to_prefill_dispatch (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=4) (running : s.status=.running)
    (reached : runState p profile initial thread O (firstBarrierSteps p thread)=
      firstBarrierState p thread s) :
    runState p profile initial thread O (firstBarrierSteps p thread+2)=prefillEntry p thread s := by
  have frame:=first_barrier_frame p thread s pc
  have next:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O
    (firstBarrierSteps p thread) (firstBarrierState p thread s) (afterFirstBarrier p thread s)
    (.barrier ⟨.sync,.immediate (.bits 32 0),none,true⟩) reached (frame.2.1.trans running)
    (by rw [frame.1];exact first_barrier_source) (actual_first_barrier p profile initial thread O s)
  change runState p profile initial thread O (firstBarrierSteps p thread+1)=_ at next
  change MachineState.tick program (geometry p) thread profile (memory p initial) O
    (runState p profile initial thread O (firstBarrierSteps p thread+1))=_
  rw [next]
  have hs : (afterFirstBarrier p thread s).status=.running := frame.2.1.trans running
  have hp : (afterFirstBarrier p thread s).pc=11 := by
    change (firstBarrierState p thread s).pc+1=11
    omega
  simp only [MachineState.tick,hs,hp]
  exact actual_prefill_guard p profile initial thread O s running

#print axioms first_barrier_predicate
#print axioms first_barrier_source
#print axioms prefill_guard_source
#print axioms actual_first_barrier
#print axioms actual_prefill_guard
#print axioms run_to_prefill_dispatch
end HopperMatmulParam
