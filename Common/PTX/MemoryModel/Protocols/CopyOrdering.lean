import Common.PTX.MemoryModel.Protocols.AsyncGroups
import Common.PTX.MemoryModel.Relations.ProxyOrdering

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

def copyIssueOrder (g : ExecutionGraph Byte) (issue effect : Nat) : Prop :=
  g.asyncIssueOrder issue effect ∧
  ∃ point record, g.asyncIssue? issue = some (point, record) ∧
    record.completion = .group .copy

/-- §8.9.1.1 orders the read and write belonging to the same cp.async.
It does not order data effects of different copies, even in one group. -/
def copyReadWriteOrder (g : ExecutionGraph Byte) (read write : Nat) : Prop :=
  ∃ issue point record readOperation writeOperation,
    g.asyncIssue? issue = some (point, record) ∧
    record.completion = .group .copy ∧
    g.asyncEffectOf issue read ∧ g.asyncEffectOf issue write ∧ read ≠ write ∧
    g.memory? read = some readOperation ∧ readOperation.read.isSome ∧
    g.memory? write = some writeOperation ∧ writeOperation.write.isSome

def copyGroupCompletionOrder (g : ExecutionGraph Byte) (effect wait : Nat) : Prop :=
  g.groupCompletionOrder effect wait ∧
  ∃ point record, g.asyncWait? wait = some (point, record) ∧ record.family = .copy

def copyStepOrder (g : ExecutionGraph Byte) (x y : Nat) : Prop :=
  g.copyIssueOrder x y ∨ g.copyReadWriteOrder x y ∨ g.copyGroupCompletionOrder x y

/-- The cp.async group-completion component. This is not the completed model:
bulk complete-tx/mbarrier visibility and WGMMA register synchronization must
not be inserted as indiscriminate transitive data-to-control edges here. -/
def copyBaseCausality (g : ExecutionGraph Byte) (matching : BarrierMatching) : Rel Nat :=
  Rel.TC (fun x y => g.po x y ∨ g.ordinarySW matching x y ∨ g.copyStepOrder x y)

def copyCause (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (b : PhysicalByte) : Rel Nat :=
  g.causeForBase (g.copyBaseCausality matching) b

theorem po_into_copy_base (g : ExecutionGraph Byte) (matching : BarrierMatching)
    {x y : Nat} (h : g.po x y) : g.copyBaseCausality matching x y :=
  Rel.TC.edge (Or.inl h)

theorem sw_into_copy_base (g : ExecutionGraph Byte) (matching : BarrierMatching)
    {x y : Nat} (h : g.ordinarySW matching x y) : g.copyBaseCausality matching x y :=
  Rel.TC.edge (Or.inr (Or.inl h))

theorem copy_order_into_copy_base (g : ExecutionGraph Byte) (matching : BarrierMatching)
    {x y : Nat} (h : g.copyStepOrder x y) : g.copyBaseCausality matching x y :=
  Rel.TC.edge (Or.inr (Or.inr h))

theorem copy_cause_after_group_wait (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (b : PhysicalByte)
    (write wait read : Nat) (address : ByteAddress)
    (hw : g.accessesAddress write address b) (hr : g.accessesAddress read address b)
    (hpw : g.memoryProxy write .generic) (hpr : g.memoryProxy read .generic)
    (hwait : g.copyGroupCompletionOrder write wait) (hafter : g.po wait read) :
    g.copyCause matching b write read := by
  apply g.generic_cause_for_base (g.copyBaseCausality matching) b
    write read address hw hr hpw hpr
  exact Rel.tc_trans
    (g.copy_order_into_copy_base matching (Or.inr (Or.inr hwait)))
    (g.po_into_copy_base matching hafter)

theorem copy_cause_after_cta_barrier (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (b : PhysicalByte)
    (write wait arrive ret read : Nat) (address : ByteAddress)
    (hw : g.accessesAddress write address b) (hr : g.accessesAddress read address b)
    (hpw : g.memoryProxy write .generic) (hpr : g.memoryProxy read .generic)
    (hwait : g.copyGroupCompletionOrder write wait) (harrive : g.po wait arrive)
    (hbarrier : g.barrierSW matching arrive ret) (hread : g.po ret read) :
    g.copyCause matching b write read := by
  apply g.generic_cause_for_base (g.copyBaseCausality matching) b
    write read address hw hr hpw hpr
  apply Rel.tc_trans (g.copy_order_into_copy_base matching (Or.inr (Or.inr hwait)))
  apply Rel.tc_trans (g.po_into_copy_base matching harrive)
  apply Rel.tc_trans
    (g.sw_into_copy_base matching (Or.inr (Or.inl hbarrier)))
  exact g.po_into_copy_base matching hread

theorem copy_buffer_reuse_after_wait (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (b : PhysicalByte)
    (oldWrite wait nextIssue nextWrite : Nat) (address : ByteAddress)
    (hold : g.accessesAddress oldWrite address b)
    (hnext : g.accessesAddress nextWrite address b)
    (hpold : g.memoryProxy oldWrite .generic)
    (hpnext : g.memoryProxy nextWrite .generic)
    (hwait : g.copyGroupCompletionOrder oldWrite wait)
    (hbefore : g.po wait nextIssue) (hissue : g.copyIssueOrder nextIssue nextWrite) :
    g.copyCause matching b oldWrite nextWrite := by
  apply g.generic_cause_for_base (g.copyBaseCausality matching) b
    oldWrite nextWrite address hold hnext hpold hpnext
  apply Rel.tc_trans (g.copy_order_into_copy_base matching (Or.inr (Or.inr hwait)))
  exact Rel.tc_trans (g.po_into_copy_base matching hbefore)
    (g.copy_order_into_copy_base matching (Or.inl hissue))

end ExecutionGraph
end PTX.Model
