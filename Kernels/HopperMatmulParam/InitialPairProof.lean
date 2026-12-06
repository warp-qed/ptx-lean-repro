import Kernels.HopperMatmulParam.InitialTmaProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem expect_frame (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (s : MachineState) :
    (expectResult p thread stage s).pc=s.pc+1 ∧
    (expectResult p thread stage s).status=s.status ∧
    (expectResult p thread stage s).registers=s.registers ∧
    (expectResult p thread stage s).instruction=s.instruction+1 ∧
    (expectResult p thread stage s).query=s.query :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem actual_initial_tma_pair (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (stage : Fin 2) (s : MachineState)
    (reached : runState p profile initial thread O index=s)
    (pc : s.pc=12+3*stage.val) (running : s.status=.running) :
    ∃ a b,
      runState p profile initial thread O (index+1)=expectResult p thread stage s ∧
      runState p profile initial thread O (index+2)=a ∧
      runState p profile initial thread O (index+3)=b ∧
      TmaTransfer p initial thread O (initialTmaSpec stage 0) (expectResult p thread stage s) a ∧
      TmaTransfer p initial thread O (initialTmaSpec stage 1) a b ∧
      b.pc=s.pc+3 ∧ b.registers=s.registers ∧ b.status=s.status ∧
      b.instruction=s.instruction+3 := by
  have runExpect:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O
    index s (expectResult p thread stage s) (.mbarrier (expectSpec stage))
    reached running (by rw [pc];exact expect_source_fetch stage)
    (actual_expect p initial thread O stage s)
  change runState p profile initial thread O (index+1)=_ at runExpect
  have frame:=expect_frame p thread stage s
  obtain ⟨a,runA,dataA⟩:=complete_initial_tma p profile initial thread O steps (index+1) complete
    stage 0 (expectResult p thread stage s) runExpect
    (by rw [frame.1,pc];omega) (frame.2.1.trans running)
  change runState p profile initial thread O (index+2)=a at runA
  obtain ⟨b,runB,dataB⟩:=complete_initial_tma p profile initial thread O steps (index+2) complete
    stage 1 a runA
    (by rw [dataA.pc,frame.1,pc];omega)
    (dataA.status.trans (frame.2.1.trans running))
  change runState p profile initial thread O (index+3)=b at runB
  refine ⟨a,b,runExpect,runA,runB,dataA,dataB,?_,?_,?_,?_⟩
  · rw [dataB.pc,dataA.pc,frame.1]
  · exact dataB.registers.trans (dataA.registers.trans frame.2.2.1)
  · exact dataB.status.trans (dataA.status.trans frame.2.1)
  · rw [dataB.instruction,dataA.instruction,frame.2.2.2.1]

#print axioms expect_frame
#print axioms actual_initial_tma_pair
end HopperMatmulParam
