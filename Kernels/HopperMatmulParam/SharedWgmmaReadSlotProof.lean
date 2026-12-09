import Kernels.HopperMatmulParam.ReadSlotOutputProof
import Kernels.HopperMatmulParam.MemoryRaceFoundationProof
import Common.Proof.Execution.Collectives.WgmmaReadIdentityRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual WGMMA read touching shared storage has a real input slot
0..8 of that exact operation. This excludes phantom extra input reads by
source semantics, without adding a read-coverage assumption to Consistent. -/
theorem graph_shared_wgmma_read_slot
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (issueHere : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩))
    (read : Nat) (readOf : (w.graph e).wgmmaReadOf operation read)
    (event : Event SymbolicByte) (here : (w.graph e).event? read=some event)
    (memoryOp : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (w.graph e).memory? read=some memoryOp) (selected : memoryOp.read=some access)
    (byte : PhysicalByte) (value : SymbolicByte)
    (physical : access.atPhysical (memory p initial).layout byte value)
    (allocation : byte.allocation=6) :
    ∃ slot,slot < 9 ∧ event.origin=.asynchronous point.thread point.instruction 0 slot := by
  have identity:=(w.graph e).wgmma_read_identity operation point n record issueHere read readOf event here
  have kind:=graph_read_slot_kind p profile initial a b pre e w complete read event here memoryOp access found selected
  rcases kind with ordinary | descriptor | global | input
  · rw [identity] at ordinary
    cases ordinary
  · obtain ⟨issuer,instruction,slot,origin⟩:=descriptor
    rw [origin] at identity
    cases identity
  · obtain ⟨device,space⟩:=global
    obtain ⟨virtual,readValue,layout⟩:=physical
    have contains : access.footprint.contains virtual := by
      by_contra missing
      simp [MemoryAccess.atAddress,missing] at readValue
    have global : virtual.space=.global device:=contains.1.trans space
    exact False.elim (global_layout_not_shared p initial virtual device global byte layout allocation)
  · obtain ⟨issuer,instruction,slot,bound,origin⟩:=input
    rw [origin] at identity
    have equal:=Option.some.inj identity
    have owner:=congrArg AsyncIdentity.issuer equal
    have clock:=congrArg AsyncIdentity.instruction equal
    change issuer=point.thread at owner
    change instruction=point.instruction at clock
    exact ⟨slot,bound,by simpa only [owner,clock] using origin⟩

#print axioms graph_shared_wgmma_read_slot
end HopperMatmulParam
