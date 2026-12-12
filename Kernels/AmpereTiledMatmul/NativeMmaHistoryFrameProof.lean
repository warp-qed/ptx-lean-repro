import Kernels.AmpereTiledMatmul.NativeIterationWitnessFrameProof
namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- One mathematical accumulator link, tied to the actual dynamic MMA event
and a single fixed complete-candidate witness; not a substitute interpreter. -/
def MmaLink (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (index : Nat)
    (before after : Fin 4 → ℝ) : Prop :=
  ∃ (input output : MachineState) (d : MachineState.MmaData) (id : Nat) (group : Mma16816Group),
    runNative p profile thread larger (e.execution.oracle thread) (index+9)=input ∧
    runNative p profile thread larger (e.execution.oracle thread) (index+10)=output ∧
    d.valid input output (geometry p) thread (e.execution.oracle thread) mmaInstruction ∧
    d.accumulator=before ∧ d.result=after ∧
    (w.graph e).mma16816? id=some
      (⟨(geometry p).threadId thread,input.instruction,0,0⟩,d.record input mmaInstruction) ∧
    (w.graph e).validMma16816Group w.mma id
      ⟨(geometry p).threadId thread,input.instruction,0,0⟩ (d.record input mmaInstruction) group ∧
    ∀ i : Fin 4,d.result i=mma16816Expected group.record ((geometry p).threadId thread).lane i

def AccumulationHistory (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (index : Nat) (start : Fin 4 → ℝ) :
    Nat → (Fin 4 → ℝ) → Prop
  | 0,last=>last=start
  | count+1,last=>∃ previous,
    AccumulationHistory p profile initial larger extension e w thread index start count previous ∧
    MmaLink p profile initial larger extension e w thread (index+15*count) previous last

/-- Any finite prefix of active K iterations follows the original 15-step
loop. The premise is about the actual typed read words and modular counter
values, not an extra launch Pre or an expected Oracle answer. -/
theorem actual_active_mma_history (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (inputs : ReadParams)
    (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      ∃ (next : MachineState) (last : Fin 4 → ℝ),
        runNative p profile thread larger (e.execution.oracle thread) (index+15*count)=next ∧
        next.pc=75 ∧ next.status=.running ∧
        LoopRegisters p thread inputs (pointerAt a count) (pointerAt b count) (counterAt counter count) last next ∧
        AccumulationHistory p profile initial larger extension e w thread index accumulator count last := by
  intro count
  induction count with
  | zero=>
    intro _
    exact ⟨s,accumulator,by simpa only [Nat.mul_zero,Nat.add_zero] using hstart,hpc,hs,regs,rfl⟩
  | succ count ih=>
    intro active
    obtain ⟨previous,previousAccumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,history⟩:=
      ih (by intro earlier bound;exact active earlier (by omega))
    obtain ⟨next,mmaInput,mmaOutput,d,id,group,runInput,runOutput,runNext,pcNext,statusNext,
      regsNext,valid,accumulatorInput,event,matched,result⟩:=
      actual_iteration_with_witness p profile initial larger extension e admitted complete w constraints thread
        (index+15*count) inputs (pointerAt a count) (pointerAt b count) (counterAt counter count)
        previousAccumulator previous runPrevious pcPrevious statusPrevious regsPrevious (active count (by omega))
    have time : index+15*count+15=index+15*(count+1) := by omega
    rw [time] at runNext
    refine ⟨next,d.result,runNext,pcNext,statusNext,regsNext,previousAccumulator,history,?_⟩
    exact ⟨mmaInput,mmaOutput,d,id,group,runInput,runOutput,valid,accumulatorInput,rfl,event,matched,result⟩

#print axioms actual_active_mma_history
end AmpereTiledMatmul.NativeFrame
