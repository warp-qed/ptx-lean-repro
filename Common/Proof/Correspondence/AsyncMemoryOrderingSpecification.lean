import Common.PTX.MemoryModel.Protocols.CopyOrdering
import Mathlib.Data.Finset.Card

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- Reference clauses for PTX9.4 §8.9.1.1/§9.7.10.28.3. The finite
index set enumerates real events; only po selects their dynamic history.
These definitions do not call the implementation's issue/effect/group rules. -/
def ISAAsyncIssueAt (g : ExecutionGraph Byte) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord) : Prop :=
  g.event? id=some ⟨.program point,.asyncIssue record⟩

def ISAAsyncDataAt (g : ExecutionGraph Byte) (identity : AsyncIdentity)
    (id : Nat) (operation : MemoryOperation Byte) : Prop :=
  ∃ issuer instruction agent slot,
    g.event? id=some ⟨.asynchronous issuer instruction agent slot,.memory operation⟩ ∧
    identity=⟨issuer,instruction,agent⟩

def ISAAsyncIssueDataOrder (g : ExecutionGraph Byte) (issue effect : Nat) : Prop :=
  ∃ point record operation,
    g.ISAAsyncIssueAt issue point record ∧
    record.identity.issuer=point.thread ∧ record.identity.instruction=point.instruction ∧
    g.ISAAsyncDataAt record.identity effect operation ∧
    record.completion≠.group .wgmma

def ISACopyReadWriteOrder (g : ExecutionGraph Byte) (read write : Nat) : Prop :=
  ∃ issue point record readOperation writeOperation,
    g.ISAAsyncIssueAt issue point record ∧
    record.identity.issuer=point.thread ∧ record.identity.instruction=point.instruction ∧
    record.completion=.group .copy ∧ read≠write ∧
    g.ISAAsyncDataAt record.identity read readOperation ∧ readOperation.read.isSome ∧
    g.ISAAsyncDataAt record.identity write writeOperation ∧ writeOperation.write.isSome

def ISAAsyncCommitAt (g : ExecutionGraph Byte) (id : Nat) (family : AsyncFamily) : Prop :=
  ∃ point,g.event? id=some ⟨.program point,.asyncCommit family⟩

noncomputable def ISACommittedBefore (g : ExecutionGraph Byte) (family : AsyncFamily) (id : Nat) : Nat := by
  classical
  exact ((Finset.range g.events.length).filter fun commit=>
    g.ISAAsyncCommitAt commit family ∧ g.po commit id).card

def ISAFirstCommitAfter (g : ExecutionGraph Byte) (family : AsyncFamily) (issue commit : Nat) : Prop :=
  g.ISAAsyncCommitAt commit family ∧ g.po issue commit ∧
    ∀ middle,g.ISAAsyncCommitAt middle family → g.po issue middle → ¬g.po middle commit

def ISAGroupCompletionOrder (g : ExecutionGraph Byte) (effect wait : Nat) : Prop :=
  ∃ issue point record waitPoint waitRecord commit operation,
    g.ISAAsyncIssueAt issue point record ∧
    record.identity.issuer=point.thread ∧ record.identity.instruction=point.instruction ∧
    g.event? wait=some ⟨.program waitPoint,.asyncWait waitRecord⟩ ∧
    record.completion=.group waitRecord.family ∧
    g.ISAFirstCommitAfter waitRecord.family issue commit ∧ g.po commit wait ∧
    g.ISACommittedBefore waitRecord.family commit+waitRecord.pending<g.ISACommittedBefore waitRecord.family wait ∧
    g.ISAAsyncDataAt record.identity effect operation ∧
    (waitRecord.completion=.full ∨ waitRecord.completion=.read ∧ operation.read.isSome)
end PTX.Model.ExecutionGraph
