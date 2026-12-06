import Kernels.HopperMatmulParam.WgmmaPropertyLoopProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A property proved of emitted records, not a new condition on Consistent. -/
def registerSafetyProperty {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness) : WgmmaIssueProperty :=
  fun point n record=>∀ operation,(w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩) →
    (w.graph e).wgmmaRegisterSafe e.execution operation point record

theorem IterationSnapshot.register_safety_property
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (entry : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    {index : Nat} {counter tripCount : BitVec 32} {producer : Bool} {state : MachineState}
    (snapshot : IterationSnapshot p initial profile thread (e.execution.oracle thread) index counter tripCount producer state)
    (pc : state.pc=24) (running : state.status=.running) (lower : prefillSteps p thread+6≤ index)
    (property : WgmmaPropertyState (registerSafetyProperty e w) state) :
    WgmmaPropertyState (registerSafetyProperty e w) snapshot.final := by
  apply snapshot.issue_property property
  intro operation found
  exact compute_register_safe p profile initial matrixA matrixB pre e w constraints admitted complete thread entry index counter
    state snapshot.computed snapshot.computeRun pc running lower operation found

theorem LoopTrace.register_safety_property
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (entry : EntrySnapshot p initial profile thread (e.execution.oracle thread))
    {tripCount : BitVec 32} {producer : Bool} {index count : Nat} {counter : BitVec 32}
    {state final : MachineState}
    (trace : LoopTrace p initial profile thread (e.execution.oracle thread) tripCount producer index counter state count final) :
    state.pc=24 → state.status=.running → prefillSteps p thread+6≤ index →
    WgmmaPropertyState (registerSafetyProperty e w) state →
    WgmmaPropertyState (registerSafetyProperty e w) final := by
  induction trace with
  | finish snapshot exit=>
    intro pc running lower property
    exact snapshot.register_safety_property p profile initial matrixA matrixB pre e w constraints admitted complete thread entry
      pc running lower property
  | @advance currentIndex currentCounter currentState snapshot again remaining finalState tail ih=>
    intro pc running lower property
    have frame:=loop_backedge_frame currentCounter tripCount snapshot.refilled snapshot.refillPC
    have nextPC : snapshot.final.pc=24 := by
      simpa only [IterationSnapshot.final,again,reduceIte] using frame.1
    have nextRunning : snapshot.final.status=.running :=
      frame.2.1.trans snapshot.refillRunning
    exact ih nextPC nextRunning (by omega)
      (snapshot.register_safety_property p profile initial matrixA matrixB pre e w constraints admitted complete thread entry
        pc running lower property)

#print axioms IterationSnapshot.register_safety_property
#print axioms LoopTrace.register_safety_property
end HopperMatmulParam
