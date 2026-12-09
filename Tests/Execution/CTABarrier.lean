import Frontend
import Common.Proof

namespace PTX.Model.Tests.CTABarrierExecution
def previewResource : Operand:=.immediate (.bits 32 0)
open Source

theorem immediate_barrier_actual_step (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (running : s.status=.running) :
    s.step geometry thread profile environment oracle
      ⟨none,.barrier ⟨.sync,previewResource,none,true⟩⟩=
      (s.emitKinds geometry thread [.barrierArrive ⟨0,none,true⟩,.barrierReturn ⟨0,none,true⟩]).advance := by
  simp only [MachineState.step,running]
  rfl

theorem decoded_barrier_actual_event_pair (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (running : s.status=.running) :
    ∃ next : MachineState,
      decodeFullCTABarrierOpcode ⟨[],[]⟩ "bar.sync" [.literal "0"]=
        .ok (.barrier ⟨.sync,previewResource,none,true⟩) ∧
      s.step geometry thread profile environment oracle
        ⟨none,.barrier ⟨.sync,previewResource,none,true⟩⟩=next ∧
      next.events=s.events++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,.barrierArrive ⟨0,none,true⟩⟩,
         ⟨.program ⟨geometry.threadId thread,s.instruction,1,1⟩,.barrierReturn ⟨0,none,true⟩⟩] ∧
      next.query=s.query ∧ next.registers=s.registers := by
  refine ⟨(s.emitKinds geometry thread [.barrierArrive ⟨0,none,true⟩,.barrierReturn ⟨0,none,true⟩]).advance,
    (by rfl),immediate_barrier_actual_step s geometry thread profile environment oracle running,rfl,rfl,rfl⟩

#print axioms immediate_barrier_actual_step
#print axioms decoded_barrier_actual_event_pair
end PTX.Model.Tests.CTABarrierExecution
