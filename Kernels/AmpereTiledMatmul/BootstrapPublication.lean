import Kernels.AmpereTiledMatmul.BootstrapCopyRun
import Kernels.AmpereTiledMatmul.CopyPublishProof
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

def published (lane : Fin 32) : MachineState :=
  copyPublished params (thread 1 lane) (afterCopyB lane)

theorem after_b_control (lane : Fin 32) :
    (afterCopyB lane).pc=79 ∧ (afterCopyB lane).status=.running ∧
    (afterCopyB lane).query=8 ∧ (afterCopyB lane).instruction=80 := by
  have h:=after_a_control lane
  have pc : (afterCopyB lane).pc=(afterCopyA lane).pc+1 := by simp only [afterCopyB,MachineState.advance]
  have status : (afterCopyB lane).status=(afterCopyA lane).status := by simp only [afterCopyB,MachineState.advance]
  have query : (afterCopyB lane).query=(afterCopyA lane).query+1 := by simp only [afterCopyB,MachineState.advance]
  have clock : (afterCopyB lane).instruction=(afterCopyA lane).instruction+1 := by simp only [afterCopyB,MachineState.advance]
  exact ⟨pc.trans (congrArg (fun n : Nat=>n+1) h.1),status.trans h.2.1,
    query.trans (congrArg (fun n : Nat=>n+1) h.2.2.1),
    clock.trans (congrArg (fun n : Nat=>n+1) h.2.2.2)⟩

theorem after_b_registers (lane : Fin 32) :
    InitialLoopRegisters params (thread 1 lane) params.n (inputs 1).k params.a params.b
      (afterCopyB lane) := by
  have regs:=after_a_registers lane
  constructor
  · simpa only [afterCopyB,MachineState.advance] using regs.aSource
  · simpa only [afterCopyB,MachineState.advance] using regs.bSource
  · simpa only [afterCopyB,MachineState.advance] using regs.aCopy
  · simpa only [afterCopyB,MachineState.advance] using regs.bCopy
  · simpa only [afterCopyB,MachineState.advance] using regs.aRow
  · simpa only [afterCopyB,MachineState.advance] using regs.bRow
  · simpa only [afterCopyB,MachineState.advance] using regs.inner
  · simpa only [afterCopyB,MachineState.advance] using regs.counter
  · simpa only [afterCopyB,MachineState.advance] using regs.accumulators

theorem actual_publication (profile : MachineProfile) (lane : Fin 32) (tail : Oracle) :
    runState params profile (thread 1 lane) (oracle 1 (copyTail tail)) 82=published lane :=
  publication_after_actual_copies params profile (thread 1 lane) (oracle 1 (copyTail tail))
    (afterCopyB lane) (actual_copy_b profile lane tail) (after_b_control lane).1
    (after_b_control lane).2.1

theorem published_control (lane : Fin 32) :
    (published lane).pc=82 ∧ (published lane).status=.running ∧
    (published lane).query=8 ∧ (published lane).instruction=83 := by
  obtain ⟨pc,status,query,clock⟩:=after_b_control lane
  have frame:=publication_control_frame params (thread 1 lane) (afterCopyB lane)
  exact ⟨by change (copyPublished _ _ _).pc=_;rw [frame.1,pc],
    frame.2.2.1.trans status,frame.2.2.2.1.trans query,
    by change (copyPublished _ _ _).instruction=_;rw [frame.2.1,clock]⟩

theorem published_registers (lane : Fin 32) :
    InitialLoopRegisters params (thread 1 lane) params.n (inputs 1).k params.a params.b
      (published lane) := by
  have regs:=after_b_registers lane
  have same := (publication_control_frame params (thread 1 lane) (afterCopyB lane)).2.2.2.2
  constructor
  · simpa only [published,same] using regs.aSource
  · simpa only [published,same] using regs.bSource
  · simpa only [published,same] using regs.aCopy
  · simpa only [published,same] using regs.bCopy
  · simpa only [published,same] using regs.aRow
  · simpa only [published,same] using regs.bRow
  · simpa only [published,same] using regs.inner
  · simpa only [published,same] using regs.counter
  · simpa only [published,same] using regs.accumulators

#print axioms after_b_control
#print axioms after_b_registers
#print axioms actual_publication
#print axioms published_control
#print axioms published_registers
end AmpereTiledMatmul.ParameterDependencyForward
