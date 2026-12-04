import Kernels.HopperMatmul.SourceControlLogProof
import Kernels.HopperMatmul.MapControlLogProof
import Kernels.HopperMatmul.RefillMapValueProof
import Kernels.HopperMatmul.PrefillMapValueProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem SourceMapControlIteration.to_source_control
    (p : Params) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (tripCount : BitVec 32) (producer : Bool) (iteration : SourceIteration)
    (actual : SourceMapControlIteration p profile thread O tripCount producer iteration) :
    SourceControlIteration p profile thread O tripCount producer iteration := by
  obtain ⟨index,entry,snapshot,pc,running,clock,maps⟩:=actual
  exact ⟨index,entry,snapshot,pc,running,clock⟩

/-- The original parameter recovery supplies the initial map-register
invariant. The SAME joint log retains actual CTA/WGMMA/refill identities
and the invariant at every real source iteration. Laws remain explicit. -/
theorem graph_original_pre_map_control_log_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p profile thread (e.execution.oracle thread) (e.execution.steps thread)) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p profile thread (e.execution.oracle thread)
        snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      (∀ returning,sourceCtaPoints returning snapshot.output.final.events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) ∧
      sourceWgmmaPoints snapshot.output.final.events=
        log.map (fun iteration=>sourceComputePoint p thread (iteration.1,iteration.2-3)) ∧
      sourceArrivals snapshot.output.final.events=
        (if producerFlag p thread then [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [])++
          log.flatMap (fun iteration=>refillArrivalLog p thread snapshot.entry.tripCount
            (producerFlag p thread) (iteration.1,iteration.2+6)) := by
  have recovered:=entry_parameters_of_enabled_witness p profile initial a b pre e admission complete w laws thread snapshot.entry
  have maps (role : Fin 2) : snapshot.entry.ready.registers (20+role.val)=
      some (.bits 64 (p.pointer (tensorMapBuffer role))):=by
    fin_cases role
    · have known:=snapshot.entry.readyMapA
      rw [recovered.1] at known
      exact known
    · have known:=snapshot.entry.readyMapB
      rw [recovered.2.1] at known
      exact known
  exact snapshot.source_map_control_log (complete thread) maps

#print axioms SourceMapControlIteration.to_source_control
#print axioms graph_original_pre_map_control_log_of_enabled_laws
end HopperMatmul
