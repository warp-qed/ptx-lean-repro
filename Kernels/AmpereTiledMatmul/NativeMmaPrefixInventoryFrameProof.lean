import Kernels.AmpereTiledMatmul.NativeMmaSliceInventoryFrameProof
import Kernels.AmpereTiledMatmul.MmaCompleteInventoryProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

theorem parameter_no_mma (thread : ThreadCoord (geometry p)) :
    NoMmaEvents p thread (runNative p profile thread larger (e.execution.oracle thread) 6) := by
  rw [actual_parameter_prefix p larger extension profile thread (e.execution.oracle thread) 6 (by decide)]
  exact parameter_prefix_no_mma p thread (parameterArguments p) 6 (by decide)

theorem consistent_active_entry_no_mma (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    NoMmaEvents p thread (runNative p profile thread larger (e.execution.oracle thread) 75) := by
  rw [actual_active_entry_normal_form p larger extension profile thread (e.execution.oracle thread) active]
  let s6:=runNative p profile thread larger (e.execution.oracle thread) 6
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  exact no_mma_events_eq p thread _ _
    (parameter_no_mma p profile initial a b pre larger extension e complete w constraints thread)
    (shared.trans (copies.trans tile))

theorem consistent_inactive_no_mma (thread : ThreadCoord (geometry p))
    (inactive : tileInactive p thread p.m p.n=true) :
    NoMmaEvents p thread (e.execution.finalState thread) := by
  have control:=parameter_control p larger extension profile thread (e.execution.oracle thread)
  have dispatch:=actual_dispatch p larger extension profile thread (e.execution.oracle thread)
  have run21:=inactive_actual_exit p larger extension profile thread (e.execution.oracle thread)
    p.m p.n _ control.2 inactive dispatch
  have exited : (runNative p profile thread larger (e.execution.oracle thread) 21).status=.exited:=by rw [run21];rfl
  change NoMmaEvents p thread (runNative p profile thread larger (e.execution.oracle thread) (e.execution.steps thread))
  rw [exited_states_equal p larger profile thread (e.execution.oracle thread) (e.execution.steps thread) 21
    (complete thread) exited,run21]
  apply no_mma_exit
  exact no_mma_events_eq p thread _ _
    (parameter_no_mma p profile initial a b pre larger extension e complete w constraints thread)
    (dispatch_frame p thread p.m p.n _).2.2.1

end
#print axioms consistent_active_entry_no_mma
#print axioms consistent_inactive_no_mma
end AmpereTiledMatmul.NativeFrame
