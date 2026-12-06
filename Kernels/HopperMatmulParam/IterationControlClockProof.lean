import Kernels.HopperMatmulParam.CtaSourceSynchronizationProof
import Kernels.HopperMatmulParam.SourceArrivalClockProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual source CTA invocation clock of this iteration. -/
def IterationSnapshot.ctaClock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) : Nat :=
  snapshot.computed.issued.instruction+2

theorem ComputeSnapshot.issued_instruction {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) :
    snapshot.issued.instruction=(descriptorPrefix counter snapshot.waited 5).instruction+1 := by
  have evaluation:=MachineState.evalWgmma_of_data (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) O multiplySpec snapshot.data snapshot.valid
  exact MachineState.evalWgmma_instruction (descriptorPrefix counter snapshot.waited 5)
    snapshot.issued (geometry p) thread (memory p initial) O multiplySpec evaluation

theorem IterationSnapshot.wgmma_cta_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    (descriptorPrefix counter snapshot.computed.waited 5).instruction+3=snapshot.ctaClock := by
  rw [IterationSnapshot.ctaClock,snapshot.computed.issued_instruction]

/-- Only an actual enabled producer refill contributes an arrive; that
arrive is six instructions after this iteration's CTA invocation. -/
theorem IterationSnapshot.refill_cta_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (active : (refillFlag counter tripCount && producer)=true) :
    (refillDispatch counter tripCount producer snapshot.computed.final).instruction=
      snapshot.ctaClock+6 := by
  have flags : refillFlag counter tripCount=true ∧ producer=true := by simpa using active
  have finalClock:=(multiply_controls_frame p thread snapshot.computed.issued).2.2.2.1
  change snapshot.computed.final.instruction=snapshot.computed.issued.instruction+3 at finalClock
  rw [refill_dispatch_instruction,finalClock]
  simp only [refillSteps,flags.1,flags.2,ite_true,IterationSnapshot.ctaClock]

theorem IterationSnapshot.source_wgmma_at_cta_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    sourceWgmmaPoints snapshot.final.events=sourceWgmmaPoints entry.events++
      [sourceComputePoint p thread (counter,snapshot.ctaClock-3)] := by
  have clock:=snapshot.wgmma_cta_clock
  have difference : snapshot.ctaClock-3=(descriptorPrefix counter snapshot.computed.waited 5).instruction := by omega
  rw [difference]
  exact snapshot.source_wgmma_points

theorem IterationSnapshot.source_arrivals_at_cta_clock {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    sourceArrivals snapshot.final.events=sourceArrivals entry.events++
      refillArrivalLog p thread tripCount producer (counter,snapshot.ctaClock+6) := by
  rw [snapshot.source_arrivals]
  by_cases active : (refillFlag counter tripCount && producer)=true
  · rw [snapshot.refill_cta_clock active]
  · have flags : ¬(refillFlag counter tripCount=true ∧ producer=true) := by simpa using active
    simp [refillArrivalLog,flags]

#print axioms ComputeSnapshot.issued_instruction
#print axioms IterationSnapshot.wgmma_cta_clock
#print axioms IterationSnapshot.refill_cta_clock
#print axioms IterationSnapshot.source_wgmma_at_cta_clock
#print axioms IterationSnapshot.source_arrivals_at_cta_clock
end HopperMatmulParam
