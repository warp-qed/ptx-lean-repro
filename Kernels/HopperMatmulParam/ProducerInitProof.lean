import Kernels.HopperMatmulParam.ThreadHeaderProof
import Kernels.HopperMatmulParam.BarrierInitProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def initialized (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    MachineState :=
  initResult p thread 1 (initResult p thread 0 (afterProducerGuard p thread s))

def publishedInit (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    MachineState :=
  {(initialized p thread s).advance with events:=(initialized p thread s).events++
    [⟨.program ⟨(geometry p).threadId thread,(initialized p thread s).instruction,0,0⟩,
      .proxyFence (asyncProxyFence .sharedCTA ((geometry p).threadId thread))⟩]}

theorem header_running (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) :
    (afterProducerGuard p thread s).status=s.status := by
  cases h : producerFlag p thread <;>
    simp [afterProducerGuard,afterProducerCompare,afterThreadIndex,h,
      MachineState.advance,MachineState.write]

theorem header_producer_pc (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (pc : s.pc=4) (producer : producerFlag p thread=true) :
    (afterProducerGuard p thread s).pc=7 := by
  simp only [afterProducerGuard,producer,reduceIte,afterProducerCompare,afterThreadIndex,
    MachineState.advance,MachineState.write]
  omega

theorem header_consumer_pc (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (consumer : producerFlag p thread=false) :
    (afterProducerGuard p thread s).pc=10 := by
  simp [afterProducerGuard,consumer]

theorem init_frame (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (stage : Fin 2) :
    (initResult p thread stage s).pc=s.pc+1 ∧
    (initResult p thread stage s).status=s.status ∧
    (initResult p thread stage s).query=s.query ∧
    (initResult p thread stage s).instruction=s.instruction+1 ∧
    (initResult p thread stage s).registers=s.registers := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_init_opcode (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (stage : Fin 2) (s : MachineState) :
    s.evalOpcode (geometry p) thread profile (memory p initial) O (.mbarrier (initSpec stage))=
      .ok (initResult p thread stage s) :=
  actual_init p initial thread O stage s

theorem init_fence_source : program[9]?=some ⟨none,.proxyFence (.async .sharedCTA)⟩ := rfl

theorem actual_init_fence (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState) :
    (initialized p thread s).evalOpcode (geometry p) thread profile (memory p initial) O
      (.proxyFence (.async .sharedCTA))=.ok (publishedInit p thread s) := rfl

theorem run_producer_initialization (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (s : MachineState)
    (pc : s.pc=4) (running : s.status=.running)
    (producer : producerFlag p thread=true)
    (reached : runState p profile initial thread O 7=afterProducerGuard p thread s) :
    runState p profile initial thread O 10=publishedInit p thread s := by
  have hpc:=header_producer_pc p thread s pc producer
  have hs:=(header_running p thread s).trans running
  have h8:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O 7
    (afterProducerGuard p thread s)
    (initResult p thread 0 (afterProducerGuard p thread s))
    (.mbarrier (initSpec 0)) reached hs
    (by rw [hpc];exact init_source_fetch 0)
    (actual_init_opcode p profile initial thread O 0 _)
  change runState p profile initial thread O 8=_ at h8
  have hi0:=init_frame p thread (afterProducerGuard p thread s) 0
  have h9:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O 8
    (initResult p thread 0 (afterProducerGuard p thread s))
    (initialized p thread s)
    (.mbarrier (initSpec 1)) h8 (hi0.2.1.trans hs)
    (by rw [hi0.1,hpc];exact init_source_fetch 1)
    (actual_init_opcode p profile initial thread O 1 _)
  change runState p profile initial thread O 9=_ at h9
  have hi1:=init_frame p thread (initResult p thread 0 (afterProducerGuard p thread s)) 1
  exact MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O 9
    (initialized p thread s) (publishedInit p thread s)
    (.proxyFence (.async .sharedCTA)) h9 (hi1.2.1.trans (hi0.2.1.trans hs))
    (by change program[(initResult p thread 1 (initResult p thread 0
          (afterProducerGuard p thread s))).pc]?=_
        rw [hi1.1,hi0.1,hpc];exact init_fence_source)
    (actual_init_fence p profile initial thread O s)

#print axioms header_running
#print axioms header_producer_pc
#print axioms header_consumer_pc
#print axioms init_frame
#print axioms actual_init_opcode
#print axioms init_fence_source
#print axioms actual_init_fence
#print axioms run_producer_initialization
end HopperMatmulParam
