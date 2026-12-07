import Kernels.HopperMatmulParam.SourceThreadInventoryProof
import Kernels.HopperMatmulParam.SourceCopyClockOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
theorem source_thread_clocks_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p))
    (log : List SourceIteration)
    (cta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) :
    log.Pairwise (fun first second=>first.2<second.2) := by
  have ordered:=complete_thread_source_cta_points_ordered p profile initial a b pre
    thread (e.execution.oracle thread) (e.execution.steps thread)
    (complete thread) admitted.instructions false
  change (sourceCtaPoints false (e.execution.finalState thread).events).Pairwise
    (fun first second=>first.1.instruction<second.1.instruction) at ordered
  rw [cta] at ordered
  have tail:=(List.pairwise_append.mp ordered).2.1
  have lifted:=List.pairwise_map.mp tail
  exact lifted

#print axioms source_thread_clocks_ordered
end HopperMatmulParam
