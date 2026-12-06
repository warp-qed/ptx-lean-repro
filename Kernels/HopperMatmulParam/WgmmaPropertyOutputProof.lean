import Kernels.HopperMatmulParam.WgmmaLoopRegisterSafetyProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {P : WgmmaIssueProperty}

theorem issue_property_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (RealMemory.writeResult (geometry p) thread state access) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance] using member
  exact issue_property _ old point n record rfl

theorem StoreTrace.issue_property {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    WgmmaPropertyState P entry → WgmmaPropertyState P final := by
  induction trace with
  | empty=>intro issue_property;exact issue_property
  | write tail bound access valid ih=>intro issue_property;exact issue_property_write_result p thread _ access (ih issue_property)

theorem issue_property_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (exitState p thread state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    simpa [exitState,MachineState.advance] using member
  exact issue_property _ old point n record rfl


#print axioms StoreTrace.issue_property
#print axioms issue_property_exit
end HopperMatmulParam
