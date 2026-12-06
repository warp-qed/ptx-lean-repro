import Kernels.HopperMatmulParam.ConsistentGroupProof
namespace HopperMatmulParam
open PTX.Model

theorem WaitTrace.control {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    entry.pc=32 → final.pc=34 ∧ final.status=entry.status := by
  induction trace with
  | success s answer=>
    intro pc
    have frame:=poll_frame p thread counter true s
    exact ⟨by simpa only [reduceIte,pc] using frame.1,frame.2.1⟩
  | retry s count final answer tail ih=>
    intro pc
    have frame:=poll_frame p thread counter false s
    obtain ⟨finalPC,status⟩:=ih (by simpa only [Bool.false_eq_true,reduceIte] using frame.1)
    exact ⟨finalPC,status.trans frame.2.1⟩

theorem ComputeSnapshot.control {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (pc : entry.pc=24) :
    snapshot.final.pc=43 ∧ snapshot.final.status=entry.status := by
  have stageFrame:=stage_frame counter entry 8 (by decide)
  obtain ⟨waitPC,waitStatus⟩:=snapshot.trace.control (by rw [stageFrame.1,pc])
  have descriptorFrame:=descriptor_frame counter snapshot.waited 5 (by decide)
  have dataFrame:=multiply_data_frame p thread (descriptorPrefix counter snapshot.waited 5) snapshot.data
  have issuedPC : snapshot.issued.pc=40 := by
    rw [snapshot.valid.nextState,dataFrame.1,descriptorFrame.1,waitPC]
  have issuedStatus : snapshot.issued.status=entry.status := by
    rw [snapshot.valid.nextState,dataFrame.2.1,descriptorFrame.2.1,waitStatus,stageFrame.2.1]
  have controlsFrame:=multiply_controls_frame p thread snapshot.issued
  exact ⟨controlsFrame.1.trans (by rw [issuedPC]),controlsFrame.2.1.trans issuedStatus⟩

#print axioms WaitTrace.control
#print axioms ComputeSnapshot.control
end HopperMatmulParam
