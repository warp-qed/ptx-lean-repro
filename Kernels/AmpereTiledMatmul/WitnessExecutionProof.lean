import Kernels.AmpereTiledMatmul.WitnessActiveExitProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def defaultTail : Oracle:=fun _=>.scalar (.bits 32 0)

/-- A particular execution candidate for each ORIGINAL admissible launch.
The branch-local ActiveInput stores only original Pre and actual activity.
No Consistent or Complete certificate is supplied by this definition. -/
noncomputable def execution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    ExecutionCandidate (kernel p profile initial):=
  ⟨fun thread=>
      if active : tileInactive p thread p.m p.n=false then
        chosenOracle p ⟨initial,a,b,pre,thread,active⟩ defaultTail
      else defaultTail,
   fun thread=>if tileInactive p thread p.m p.n then 21 else 96+15*(p.k.toNat/16)⟩

/-- Constructive completeness of the ACTUAL interpreter candidate for every
original Pre. This is not yet a Consistent AND Complete witness. -/
theorem execution_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (execution p profile initial a b pre).Complete := by
  intro thread
  cases activity : tileInactive p thread p.m p.n with
  | false=>
    let c : ActiveInput p:=⟨initial,a,b,pre,thread,activity⟩
    have actual:=actual_active_exit p profile c defaultTail
    simpa only [execution,ExecutionCandidate.finalState,kernel,activity,↓reduceDIte,
      Bool.false_eq_true,ite_false,c,runState] using actual
  | true=>
    have run:=actual_inactive_exit p profile thread defaultTail activity
    have actual : (runState p profile thread defaultTail 21).status=.exited:=by
      rw [run]
      rfl
    simpa only [execution,ExecutionCandidate.finalState,kernel,activity,
      Bool.true_eq_false,↓reduceDIte,↓reduceIte,runState] using actual

/-- MachineFault-free within this interpreter, not a certificate of external ISA/compiler UB-freedom. -/
theorem execution_fault_free (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b) :
    (execution p profile initial a b pre).FaultFree :=
  ExecutionCandidate.complete_faultFree _ (execution_complete p profile initial a b pre)

#print axioms execution_complete
#print axioms execution_fault_free
end AmpereTiledMatmul.Witness
