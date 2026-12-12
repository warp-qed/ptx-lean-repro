import Common.Proof.Correspondence.WgmmaRegisterContextRules

namespace PTX.Model.PaperWgmma

/-- Actual represented WGMMA instruction record and ordinary program origin. -/
def IssueAt (graph : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    {n : WgmmaN} (record : WgmmaIssueRecord n) : Prop :=
  graph.event? id=some ⟨.program point,.wgmmaIssue n record⟩

def ControlAt (graph : ExecutionGraph SymbolicByte) (id : Nat) (point : ProgramPoint)
    (record : WgmmaControlRecord) : Prop :=
  graph.event? id=some ⟨.program point,.wgmmaControl record⟩

/-- Register names need not be uniform values. Shared operands require the
same actual descriptor and transpose; the two A forms cannot be mixed. -/
def SameA (left right : WgmmaAStorage) : Prop :=
  match left,right with
  | .registers _,.registers _ => True
  | .shared a ta,.shared b tb => a=b ∧ ta=tb
  | _,_ => False

def Member (thread anchor : ThreadId) (lane : Fin 128) : Prop :=
  thread.cta=anchor.cta ∧ thread.warp/4=anchor.warp/4 ∧
    32*(thread.warp%4)+thread.lane.val=lane.val

def Group (graph : ExecutionGraph SymbolicByte) (matching : WgmmaMatching)
    {n : WgmmaN} (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n) : Prop :=
  ∀ lane,IssueAt graph (group.id lane) (group.point lane) (group.record lane) ∧
    Member (group.point lane).thread point.thread lane ∧
    matching.generation (group.id lane)=matching.generation id ∧
    (group.record lane).pc=record.pc ∧ (group.record lane).format=record.format ∧
    SameA (group.record lane).aStorage record.aStorage ∧
    (group.record lane).bDescriptor=record.bDescriptor ∧
    (group.record lane).transposeB=record.transposeB ∧
    (group.record lane).negateA=record.negateA ∧ (group.record lane).negateB=record.negateB

def ControlGroup (graph : ExecutionGraph SymbolicByte) (matching : WgmmaControlMatching)
    (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord) (group : WgmmaControlGroup) : Prop :=
  ∀ lane,ControlAt graph (group.id lane) (group.point lane) (group.record lane) ∧
    Member (group.point lane).thread point.thread lane ∧
    matching.generation (group.id lane)=matching.generation id ∧
    (group.record lane).pc=record.pc ∧ (group.record lane).kind=record.kind

def Issued (graph : ExecutionGraph SymbolicByte) (operation issue : Nat) : Prop :=
  ∃ (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
      (issuePoint : ProgramPoint) (issueRecord : AsyncIssueRecord),
    IssueAt graph operation point record ∧
    graph.ISAAsyncIssueAt issue issuePoint issueRecord ∧
    point.thread=issuePoint.thread ∧ point.instruction=issuePoint.instruction ∧
    issueRecord.identity=⟨point.thread,point.instruction,0⟩ ∧ issueRecord.completion=.group .wgmma

/-- Actual weak async shared element read, including its symbolic bytes.
The original element decomposition is retained,not independently certified. -/
def InputRead (graph : ExecutionGraph SymbolicByte) (point : ProgramPoint) (slot : Nat)
    (address : BitVec 64) (format : FloatFormat) (value : ℝ) (id : Nat) : Prop :=
  ∃ operation access,
    graph.event? id=some ⟨.asynchronous point.thread point.instruction 0 slot,.memory operation⟩ ∧
    operation.issuer=.gpuThread point.thread ∧ operation.kind=.load ∧
    operation.attributes=⟨.weak,none,.async⟩ ∧ operation.read=some access ∧ operation.write=none ∧
    access.footprint.space=.shared point.thread.cta ∧ access.footprint.base=address ∧
    ∃ size : access.footprint.size=format.bytes,
      ∀ i : Fin format.bytes,access.payload (i.cast size.symm)=realBytes format value i

/-- Seven original group/source fields, expressed at actual raw events.
Shared B uses the existing logical read partition, not a register layout. -/
structure GroupRules (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : WgmmaMatching) : Prop where
  form : ∀ id point n (record : WgmmaIssueRecord n), IssueAt graph id point record →
    record.format=.f16 ∨ record.format=.bf16
  complete : ∀ id point n (record : WgmmaIssueRecord n), IssueAt graph id point record →
    ∃ group, Group graph matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q n m (ra : WgmmaIssueRecord n) (rb : WgmmaIssueRecord m),
    IssueAt graph a p ra → IssueAt graph b q rb →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q n m (ra : WgmmaIssueRecord n) (rb : WgmmaIssueRecord m),
    IssueAt graph a p ra → IssueAt graph b q rb →
    graph.po a b → matching.generation a < matching.generation b
  issued : ∀ id point n (record : WgmmaIssueRecord n), IssueAt graph id point record →
    ∃ issue, Issued graph id issue
  sharedA : ∀ id point n (record : WgmmaIssueRecord n) descriptor transpose,
    IssueAt graph id point record →
    record.aStorage = .shared descriptor transpose →
    ∀ element, ∃ read,
      InputRead graph point element.val
        (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
          (WgmmaFragmentSpecification.aPosition (wgmmaThreadLane point.thread) element).row.val
          (WgmmaFragmentSpecification.aPosition (wgmmaThreadLane point.thread) element).column.val)
        record.format (record.a element) read
  sharedB : ∀ id point n (record : WgmmaIssueRecord n), IssueAt graph id point record →
    ∀ piece, ∃ read,
      InputRead graph point (8 + piece.val)
        (wgmmaOperandByteAddress record.bDescriptor .b16
          (wgmmaMajorFromTranspose record.transposeB)
          (wgmma64B n (wgmmaThreadLane point.thread) piece).column.val
          (wgmma64B n (wgmmaThreadLane point.thread) piece).row.val)
        record.format (record.b piece) read

/-- Complete actual sync.aligned controls with same PC/kind,unique per
thread/generation,and po-monotone generations. No memory SW is added. -/
structure ControlRules (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : WgmmaControlMatching) : Prop where
  complete : ∀ id point record, ControlAt graph id point record →
    ∃ group, ControlGroup graph matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q ra rb,
    ControlAt graph a p ra → ControlAt graph b q rb →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb,
    ControlAt graph a p ra → ControlAt graph b q rb →
    graph.po a b → matching.generation a < matching.generation b

end PTX.Model.PaperWgmma
