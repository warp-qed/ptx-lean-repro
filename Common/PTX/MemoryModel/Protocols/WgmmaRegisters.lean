import Common.PTX.MemoryModel.Protocols.WgmmaProtocolCore
import Common.PTX.Execution.RegisterAccess

namespace PTX.Model

def WgmmaIssueRecord.accumulatorRegisters {n : WgmmaN}
    (record : WgmmaIssueRecord n) : List Register :=
  (List.finRange n.accumulators).map record.destination

def WgmmaIssueRecord.fragmentRegisters {n : WgmmaN}
    (record : WgmmaIssueRecord n) : List Register :=
  match record.aStorage with
  | .registers fragments => (List.finRange 4).map fragments
  | .shared .. => []

def WgmmaIssueRecord.protectedRegisters {n : WgmmaN}
    (record : WgmmaIssueRecord n) : List Register :=
  record.accumulatorRegisters ++ record.fragmentRegisters

namespace ExecutionCandidate
variable {kernel : KernelLaunch}

def ordinaryRegisterTouch (e : ExecutionCandidate kernel) (thread : ThreadId)
    (instruction : Nat) (register : Register) : Prop :=
  ∃ coord : ThreadCoord kernel.geometry, kernel.geometry.threadId coord = thread ∧
    (e.ordinaryRegisterRead coord instruction register ∨
      e.ordinaryRegisterWrite coord instruction register)

def noOrdinaryRegisterTouch (e : ExecutionCandidate kernel) (thread : ThreadId)
    (first last : Nat) (register : Register) : Prop :=
  ∀ instruction, first < instruction → instruction < last →
    ¬ e.ordinaryRegisterTouch thread instruction register

end ExecutionCandidate

namespace ExecutionGraph

/-- Same m64nNk16 shape, same f32 accumulator role. The ISA's default chain
ordering applies to accumulator accesses, not an A-input access merely
aliasing the same register number. Numerical input format is not an extra
shape restriction: f16/bf16 both use this same M,N,K accumulator shape. -/
def defaultWgmmaAccumulatorOrder {n m : WgmmaN}
    (first : WgmmaIssueRecord n) (last : WgmmaIssueRecord m) (register : Register) : Prop :=
  n = m ∧ register ∈ first.accumulatorRegisters ∧ register ∈ last.accumulatorRegisters ∧
    register ∉ first.fragmentRegisters ∧ register ∉ last.fragmentRegisters

instance {n m : WgmmaN} (first : WgmmaIssueRecord n) (last : WgmmaIssueRecord m)
    (register : Register) : Decidable (defaultWgmmaAccumulatorOrder first last register) := by
  unfold defaultWgmmaAccumulatorOrder
  infer_instance

def registerFencedForWgmma {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    {n : WgmmaN} (point : ProgramPoint) (record : WgmmaIssueRecord n)
    (register : Register) : Prop :=
  ∃ fence fencePoint fenceRecord,
    g.wgmmaControl? fence = some (fencePoint, fenceRecord) ∧ fenceRecord.kind = .fence ∧
    fencePoint.thread = point.thread ∧ fencePoint.instruction < point.instruction ∧
    e.noOrdinaryRegisterTouch point.thread fencePoint.instruction point.instruction register ∧
    ∀ other p m (prior : WgmmaIssueRecord m),
      g.wgmmaIssue? other = some (p, ⟨m, prior⟩) → p.thread = point.thread →
      fencePoint.instruction < p.instruction → p.instruction < point.instruction →
      register ∈ prior.protectedRegisters →
      defaultWgmmaAccumulatorOrder prior record register

/-- Completion is derived from the actual first commit and wait_group N.
A register cannot be read or overwritten by an ordinary instruction before
that wait. Only the ISA same-shape accumulator chain is exempt for another
WGMMA access. A fence alone never substitutes for completion. -/
def wgmmaWaitBeforeRegisterUse {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    {n : WgmmaN} (operation : Nat) (point : ProgramPoint)
    (record : WgmmaIssueRecord n) (register : Register) : Prop :=
  ∃ issue waitId waitPoint waitRecord,
    g.wgmmaAsyncIssueOf operation issue ∧ g.requiredGroup issue waitId ∧
    g.asyncWait? waitId = some (waitPoint, waitRecord) ∧
    waitRecord.family = .wgmma ∧ waitRecord.completion = .full ∧
    e.noOrdinaryRegisterTouch point.thread point.instruction waitPoint.instruction register ∧
    ∀ other p m (later : WgmmaIssueRecord m),
      g.wgmmaIssue? other = some (p, ⟨m, later⟩) → p.thread = point.thread →
      point.instruction < p.instruction → p.instruction < waitPoint.instruction →
      register ∈ later.protectedRegisters →
      defaultWgmmaAccumulatorOrder record later register

/-- Computed from real execution prefixes/control events. There is no input
parameter asserting that the operation is synchronized and no Post callback.
This is the register component; collective and shared-byte visibility must
also hold before constraining numerical results. -/
def wgmmaRegisterSafe {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    {n : WgmmaN} (operation : Nat) (point : ProgramPoint)
    (record : WgmmaIssueRecord n) : Prop :=
  ∀ register ∈ record.protectedRegisters,
    g.registerFencedForWgmma e point record register ∧
    g.wgmmaWaitBeforeRegisterUse e operation point record register

theorem fenced_wgmma_has_no_intervening_ordinary_touch {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    {n : WgmmaN} (point : ProgramPoint) (record : WgmmaIssueRecord n)
    (register : Register) (h : g.registerFencedForWgmma e point record register) :
    ∃ fence fencePoint fenceRecord,
      g.wgmmaControl? fence = some (fencePoint, fenceRecord) ∧ fenceRecord.kind = .fence ∧
      fencePoint.instruction < point.instruction ∧
      e.noOrdinaryRegisterTouch point.thread fencePoint.instruction point.instruction register := by
  obtain ⟨fence, fp, fr, hf, hk, _, hb, hno, _⟩ := h
  exact ⟨fence, fp, fr, hf, hk, hb, hno⟩

theorem safe_wgmma_wait_has_no_early_ordinary_access {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    {n : WgmmaN} (operation : Nat) (point : ProgramPoint)
    (record : WgmmaIssueRecord n) (register : Register)
    (h : g.wgmmaWaitBeforeRegisterUse e operation point record register) :
    ∃ issue waitId waitPoint waitRecord,
      g.wgmmaAsyncIssueOf operation issue ∧ g.requiredGroup issue waitId ∧
      g.asyncWait? waitId = some (waitPoint, waitRecord) ∧
      waitRecord.family = .wgmma ∧
      e.noOrdinaryRegisterTouch point.thread point.instruction waitPoint.instruction register := by
  obtain ⟨issue, waitId, wp, wr, hi, hw, hg, hf, _, hno, _⟩ := h
  exact ⟨issue, waitId, wp, wr, hi, hw, hg, hf, hno⟩

end ExecutionGraph
end PTX.Model
