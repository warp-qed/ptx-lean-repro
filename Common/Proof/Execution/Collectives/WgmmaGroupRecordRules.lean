import Common.PTX.MemoryModel.Protocols.WgmmaProtocol
namespace PTX.Model.ExecutionGraph
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The collective member at the issuer's lane is the actual emitted record.
The identity follows from the existing same-generation uniqueness rule. -/
theorem wgmma_group_issuing_record {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching)
    (cause : PhysicalByte → Rel Nat) (rules : g.WgmmaProtocol e matching controls cause)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n)
    (found : g.wgmmaIssue? operation=some (point,⟨n,record⟩))
    (matched : g.validWgmmaGroup matching operation point record group) :
    group.record (wgmmaThreadLane point.thread)=record := by
  have idEq:=g.wgmma_group_contains_issuing_thread e matching controls cause rules operation point n record group found matched
  have member:=(matched (wgmmaThreadLane point.thread)).1
  rw [idEq] at member
  have pairEq:=Option.some.inj (member.symm.trans found)
  have records:=congrArg Prod.snd pairEq
  exact eq_of_heq (Sigma.mk.inj_iff.mp records).2

#print axioms wgmma_group_issuing_record
end PTX.Model.ExecutionGraph
