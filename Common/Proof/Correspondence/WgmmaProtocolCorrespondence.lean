import Common.Proof.Correspondence.WgmmaProtocolSpecification

namespace PTX.Model.PaperWgmma

theorem issue_view (graph : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    {n : WgmmaN} (record : WgmmaIssueRecord n) :
    graph.wgmmaIssue? id=some (point,⟨n,record⟩) ↔ IssueAt graph id point record := by
  constructor
  · intro found
    unfold ExecutionGraph.wgmmaIssue? at found
    cases actual : graph.event? id with
    | none => simp [actual] at found
    | some event =>
      rcases event with ⟨origin,kind⟩
      cases origin <;> cases kind <;> simp_all [IssueAt]
  · intro found
    simp only [IssueAt] at found
    simp [ExecutionGraph.wgmmaIssue?,found]

theorem control_view (graph : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (record : WgmmaControlRecord) :
    graph.wgmmaControl? id=some (point,record) ↔ ControlAt graph id point record :=
  WgmmaRegisterSpecification.control_view graph id point record

theorem same_A_iff (left right : WgmmaAStorage) : left.sameLayout right ↔ SameA left right := by
  cases left <;> cases right <;> rfl

theorem member_iff (thread anchor : ThreadId) (lane : Fin 128) :
    (sameWarpgroup thread anchor ∧ wgmmaThreadLane thread=lane) ↔ Member thread anchor lane := by
  simp only [sameWarpgroup,wgmmaThreadLane,Fin.ext_iff,Member,and_assoc]

theorem group_iff (graph : ExecutionGraph SymbolicByte) (matching : WgmmaMatching)
    {n : WgmmaN} (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n) :
    graph.validWgmmaGroup matching id point record group ↔ Group graph matching id point record group := by
  simp only [ExecutionGraph.validWgmmaGroup,Group,issue_view,same_A_iff,Member,
    sameWarpgroup,wgmmaThreadLane,Fin.ext_iff,and_assoc]

theorem control_group_iff (graph : ExecutionGraph SymbolicByte) (matching : WgmmaControlMatching)
    (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord) (group : WgmmaControlGroup) :
    graph.validWgmmaControlGroup matching id point record group ↔ ControlGroup graph matching id point record group := by
  simp only [ExecutionGraph.validWgmmaControlGroup,ControlGroup,control_view,Member,
    sameWarpgroup,wgmmaThreadLane,Fin.ext_iff,and_assoc]

theorem issued_iff (graph : ExecutionGraph SymbolicByte) (operation issue : Nat) :
    graph.wgmmaAsyncIssueOf operation issue ↔ Issued graph operation issue := by
  simp only [ExecutionGraph.wgmmaAsyncIssueOf,Issued,issue_view,graph.async_issue_iff_raw]

private theorem memory_kind (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) :
    event.memory?=some operation ↔ event.kind=.memory operation := by
  rcases event with ⟨origin,kind⟩
  cases kind <;> simp [Event.memory?]

theorem input_read_iff (graph : ExecutionGraph SymbolicByte) (point : ProgramPoint) (slot : Nat)
    (address : BitVec 64) (format : FloatFormat) (value : ℝ) (id : Nat) :
    graph.wgmmaInputRead point slot address format value id ↔
      InputRead graph point slot address format value id := by
  constructor
  · rintro ⟨event,operation,access,found,origin,memory,remaining⟩
    have selected : event.memory?=some operation := by
      simpa only [ExecutionGraph.memory?,found,Option.bind_some] using memory
    have kind := (memory_kind event operation).mp selected
    have actual : event=⟨.asynchronous point.thread point.instruction 0 slot,.memory operation⟩ := by
      cases event
      simp_all
    rw [actual] at found
    exact ⟨operation,access,found,remaining⟩
  · rintro ⟨operation,access,found,remaining⟩
    exact ⟨_,operation,access,found,rfl,by simp [ExecutionGraph.memory?,found,Event.memory?],remaining⟩

theorem half_iff (format : FloatFormat) : format.isHalf=true ↔ format=.f16 ∨ format=.bf16 := by
  cases format <;> decide

theorem group_rules_iff (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : WgmmaMatching) : graph.WgmmaGroupRules geometry matching ↔ GroupRules graph geometry matching := by
  constructor
  · intro rules
    exact {
      form := by simpa only [issue_view,half_iff] using rules.form
      complete := by simpa only [issue_view,group_iff] using rules.complete
      unique := by simpa only [issue_view] using rules.unique
      generationOrder := by simpa only [issue_view] using rules.generationOrder
      issued := by simpa only [issue_view,issued_iff] using rules.issued
      sharedA := by simpa only [issue_view,input_read_iff,WgmmaFragmentSpecification.a_correspondence] using rules.sharedA
      sharedB := by simpa only [issue_view,input_read_iff] using rules.sharedB }
  · intro rules
    exact {
      form := by simpa only [issue_view,half_iff] using rules.form
      complete := by simpa only [issue_view,group_iff] using rules.complete
      unique := by simpa only [issue_view] using rules.unique
      generationOrder := by simpa only [issue_view] using rules.generationOrder
      issued := by simpa only [issue_view,issued_iff] using rules.issued
      sharedA := by simpa only [issue_view,input_read_iff,WgmmaFragmentSpecification.a_correspondence] using rules.sharedA
      sharedB := by simpa only [issue_view,input_read_iff] using rules.sharedB }

theorem control_rules_iff (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : WgmmaControlMatching) : graph.WgmmaControlProtocol geometry matching ↔ ControlRules graph geometry matching := by
  constructor
  · intro rules
    exact {
      complete := by simpa only [control_view,control_group_iff] using rules.complete
      unique := by simpa only [control_view] using rules.unique
      generationOrder := by simpa only [control_view] using rules.generationOrder }
  · intro rules
    exact {
      complete := by simpa only [control_view,control_group_iff] using rules.complete
      unique := by simpa only [control_view] using rules.unique
      generationOrder := by simpa only [control_view] using rules.generationOrder }

#print axioms issue_view
#print axioms group_iff
#print axioms control_group_iff
#print axioms issued_iff
#print axioms input_read_iff
#print axioms group_rules_iff
#print axioms control_rules_iff
end PTX.Model.PaperWgmma
