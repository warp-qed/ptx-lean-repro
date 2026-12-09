import Common.PTX.MemoryModel.Relations.WgmmaOrdering
namespace PTX.Model.ExecutionGraph
/-- A protocol input read belongs to the actual issuing instruction's
async identity. This establishes ownership, without any automatic BC edge. -/
theorem wgmma_input_read_of
    (g : ExecutionGraph SymbolicByte) (operation : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : g.wgmmaIssue? operation=some (point,⟨n,record⟩))
    (issued : ∃ issue,g.wgmmaAsyncIssueOf operation issue)
    (read slot : Nat) (address : BitVec 64) (format : FloatFormat) (value : ℝ)
    (input : g.wgmmaInputRead point slot address format value read) :
    g.wgmmaReadOf operation read := by
  obtain ⟨issue,actual⟩:=issued
  have data:=actual
  obtain ⟨actualPoint,actualN,actualRecord,issuePoint,issueRecord,opHere,issueHere,
    sameThread,sameClock,identity,completion⟩:=data
  have pointEq:=congrArg Prod.fst (Option.some.inj (opHere.symm.trans found))
  dsimp only [Prod.fst] at pointEq
  obtain ⟨event,memory,access,here,origin,memoryHere,owner,kind,attributes,rest⟩:=input
  refine ⟨issue,memory,actual,⟨issuePoint,issueRecord,event,issueHere,here,?_⟩,
    memoryHere,kind,attributes⟩
  rw [identity,pointEq,origin]
  rfl
#print axioms wgmma_input_read_of
end PTX.Model.ExecutionGraph
