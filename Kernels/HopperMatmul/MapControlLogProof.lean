import Kernels.HopperMatmul.MapRegisterFrameProof
import Kernels.HopperMatmul.IterationControlClockProof
import Kernels.HopperMatmul.SourceArrivalOutputProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- One item of the proof log is tied to its actual interpreter compute
snapshot, with the source loop head's PC/status. This is not an execution
admission predicate or an added Pre condition. -/
def SourceMapControlIteration (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (tripCount : BitVec 32)
    (producer : Bool) (iteration : SourceIteration) : Prop :=
  ∃ (index : Nat) (entry : MachineState) (snapshot : IterationSnapshot p profile thread O index iteration.1 tripCount producer entry),
    entry.pc=24 ∧ entry.status=.running ∧ snapshot.ctaClock=iteration.2 ∧
    ∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role)))

/-- A single actual log retains CTA positions, WGMMA positions and producer
refill positions simultaneously. Separate arbitrary logs with equal lengths
would not establish this event-by-event source correspondence. -/
theorem LoopTrace.source_map_control_log {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final) :
    entry.pc=24 → entry.status=.running →
    (∀ role : Fin 2,entry.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role)))) →
    ∃ log : List SourceIteration,
      SourceIterationTrace tripCount counter log ∧
      (∀ iteration∈log,SourceMapControlIteration p profile thread O tripCount producer iteration) ∧
      (∀ returning,sourceCtaPoints returning final.events=sourceCtaPoints returning entry.events++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) ∧
      sourceWgmmaPoints final.events=sourceWgmmaPoints entry.events++
        log.map (fun iteration=>sourceComputePoint p thread (iteration.1,iteration.2-3)) ∧
      sourceArrivals final.events=sourceArrivals entry.events++
        log.flatMap (fun iteration=>refillArrivalLog p thread tripCount producer (iteration.1,iteration.2+6)) := by
  induction trace with
  | @finish index counter entry snapshot exit=>
    intro pc running maps
    refine ⟨[(counter,snapshot.ctaClock)],.finish counter snapshot.ctaClock exit,?_,?_,?_,?_⟩
    · intro iteration member
      have equal:=List.mem_singleton.mp member
      subst iteration
      exact ⟨index,entry,snapshot,pc,running,rfl,maps⟩
    · intro returning
      simpa only [List.map_cons,List.map_nil,List.singleton_append,IterationSnapshot.ctaClock]
        using snapshot.source_cta_points returning
    · simpa using snapshot.source_wgmma_at_cta_clock
    · simpa using snapshot.source_arrivals_at_cta_clock
  | @advance index counter entry snapshot again count final tail ih=>
    intro pc running maps
    have frame:=loop_backedge_frame counter tripCount snapshot.refilled snapshot.refillPC
    have nextPC : snapshot.final.pc=24 := by
      simpa only [IterationSnapshot.final,again,ite_true] using frame.1
    have nextRunning : snapshot.final.status=.running:=frame.2.1.trans snapshot.refillRunning
    obtain ⟨log,tests,actual,cta,wgmma,arrivals⟩:=ih nextPC nextRunning (fun role=>(snapshot.map_register role).trans (maps role))
    refine ⟨(counter,snapshot.ctaClock)::log,.advance counter snapshot.ctaClock again tests,?_,?_,?_,?_⟩
    · intro iteration member
      rcases List.mem_cons.mp member with equal | here
      · subst iteration
        exact ⟨index,entry,snapshot,pc,running,rfl,maps⟩
      · exact actual iteration here
    · intro returning
      rw [cta returning,snapshot.source_cta_points returning]
      simp only [List.map_cons,List.append_assoc,List.singleton_append,IterationSnapshot.ctaClock]
    · rw [wgmma,snapshot.source_wgmma_at_cta_clock]
      simp only [List.map_cons,List.append_assoc,List.singleton_append]
    · rw [arrivals,snapshot.source_arrivals_at_cta_clock]
      simp only [List.flatMap_cons,List.append_assoc]

theorem RawExecutionSnapshot.source_map_control_log
    {p : Params} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited)
    (maps : ∀ role : Fin 2,snapshot.entry.ready.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role)))) :
    ∃ log : List SourceIteration,
      SourceIterationTrace snapshot.entry.tripCount 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p profile thread O snapshot.entry.tripCount (producerFlag p thread) iteration) ∧
      (∀ returning,sourceCtaPoints returning snapshot.output.final.events=
        [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
          log.map (fun iteration=>sourceCtaPoint p thread iteration.2)) ∧
      sourceWgmmaPoints snapshot.output.final.events=
        log.map (fun iteration=>sourceComputePoint p thread (iteration.1,iteration.2-3)) ∧
      sourceArrivals snapshot.output.final.events=
        (if producerFlag p thread then [sourceArrivalAt p thread 0 13,sourceArrivalAt p thread 1 16] else [])++
          log.flatMap (fun iteration=>refillArrivalLog p thread snapshot.entry.tripCount
            (producerFlag p thread) (iteration.1,iteration.2+6)) := by
  obtain ⟨log,tests,actual,cta,wgmma,arrivals⟩:=
    snapshot.loopTrace.source_map_control_log snapshot.entry.readyPC snapshot.entry.readyRunning maps
  have address:=(output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2
  refine ⟨log,tests,actual,?_,?_,?_⟩
  · intro returning
    change sourceCtaPoints returning (exitState p thread snapshot.output.written).events=_
    rw [source_cta_points_exit,snapshot.output.trace.source_cta_points returning,address,cta returning,
      snapshot.entry.source_cta_points steps complete returning]
  · change sourceWgmmaPoints (exitState p thread snapshot.output.written).events=_
    rw [source_wgmma_points_exit,snapshot.output.trace.source_wgmma_points,address,wgmma,
      snapshot.entry.source_wgmma_points steps complete,List.nil_append]
  · change sourceArrivals (exitState p thread snapshot.output.written).events=_
    rw [source_arrivals_exit,snapshot.output.trace.source_arrivals,address,arrivals,
      snapshot.entry.source_arrivals steps complete]

#print axioms LoopTrace.source_map_control_log
#print axioms RawExecutionSnapshot.source_map_control_log
end HopperMatmul
