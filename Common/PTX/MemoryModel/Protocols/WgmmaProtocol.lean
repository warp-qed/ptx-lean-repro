import Common.PTX.MemoryModel.Protocols.WgmmaRegisters
import Common.PTX.MemoryModel.Relations.WgmmaOrdering
import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model
namespace ExecutionGraph

/-- The group shares the real instruction's input reads. Undefined memory
inputs are not converted into an assumed mathematical input matrix. -/
def wgmmaGroupInputsUntainted (g : ExecutionGraph SymbolicByte)
    (cause : PhysicalByte → Rel Nat) {n : WgmmaN} (group : WgmmaGroup n) : Prop :=
  ∀ lane read byte, g.wgmmaReadOf (group.id lane) read →
    g.toByteGraph.readsByte read byte → ¬ g.toByteGraph.tainted g.po cause read byte

def wgmmaGroupRegisterSafe {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    {n : WgmmaN} (group : WgmmaGroup n) : Prop :=
  ∀ lane, g.wgmmaRegisterSafe e (group.id lane) (group.point lane) (group.record lane)

/-- A computed guard, not an independent witness parameter saying
"well-synchronized". Every constituent uses the same actual graph/execution.
Full Consistent must tie that graph to e and supply its computed cause. -/
def wgmmaGroupSynchronized {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (cause : PhysicalByte → Rel Nat) {n : WgmmaN} (group : WgmmaGroup n) : Prop :=
  g.toByteGraph.noMixedSizeRace g.po cause ∧
    g.wgmmaGroupRegisterSafe e group ∧ g.wgmmaGroupInputsUntainted cause group

/-- Oracle D is constrained only under the actual synchronization guard.
The right-hand side reconstructs A and B from recorded register/shared reads,
and C from the real incoming accumulator. No Post or expected-value callback
is supplied by an application kernel. -/
def WgmmaResultRule {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ operation point n (record : WgmmaIssueRecord n) group,
    g.wgmmaIssue? operation = some (point, ⟨n, record⟩) →
    g.validWgmmaGroup matching operation point record group →
    g.wgmmaGroupSynchronized e cause group →
    ∀ element, record.result element =
      wgmma64Expected group.record (wgmmaThreadLane point.thread) element

/-- WGMMA instruction-specific component. It is not the full execution
consistency definition and has no standalone PTX-inclusion certification.
The current backend is dense m64nNk16 with half/bfloat inputs and f32 D. -/
structure WgmmaProtocol {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching)
    (cause : PhysicalByte → Rel Nat) : Prop where
  groups : g.WgmmaGroupRules kernel.geometry matching
  collectiveControls : g.WgmmaControlProtocol kernel.geometry controls
  result : g.WgmmaResultRule e matching cause

theorem wgmma_group_contains_issuing_thread {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching)
    (cause : PhysicalByte → Rel Nat) (rules : g.WgmmaProtocol e matching controls cause)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n)
    (hissue : g.wgmmaIssue? operation = some (point, ⟨n, record⟩))
    (hgroup : g.validWgmmaGroup matching operation point record group) :
    group.id (wgmmaThreadLane point.thread) = operation := by
  let lane := wgmmaThreadLane point.thread
  have hm := hgroup lane
  have ht : (group.point lane).thread = point.thread :=
    warpgroup_lane_identifies_thread _ _ hm.2.1 hm.2.2.1
  exact rules.groups.unique _ _ _ _ n n _ _ hm.1 hissue ht hm.2.2.2.1

theorem wgmma_result_from_synchronized_actual_group {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (matching : WgmmaMatching) (controls : WgmmaControlMatching)
    (cause : PhysicalByte → Rel Nat) (rules : g.WgmmaProtocol e matching controls cause)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n)
    (hissue : g.wgmmaIssue? operation = some (point, ⟨n, record⟩))
    (hgroup : g.validWgmmaGroup matching operation point record group)
    (hsafe : g.wgmmaGroupSynchronized e cause group) :
    ∀ element, record.result element =
      wgmma64Expected group.record (wgmmaThreadLane point.thread) element :=
  rules.result operation point n record group hissue hgroup hsafe

theorem synchronized_wgmma_has_actual_register_wait {kernel : KernelLaunch}
    (g : ExecutionGraph SymbolicByte) (e : ExecutionCandidate kernel)
    (cause : PhysicalByte → Rel Nat) {n : WgmmaN} (group : WgmmaGroup n)
    (hsafe : g.wgmmaGroupSynchronized e cause group)
    (lane : Fin 128) (register : Register)
    (hreg : register ∈ (group.record lane).protectedRegisters) :
    ∃ issue waitId waitPoint waitRecord,
      g.wgmmaAsyncIssueOf (group.id lane) issue ∧ g.requiredGroup issue waitId ∧
      g.asyncWait? waitId = some (waitPoint, waitRecord) ∧
      waitRecord.family = .wgmma ∧
      e.noOrdinaryRegisterTouch (group.point lane).thread
        (group.point lane).instruction waitPoint.instruction register := by
  exact g.safe_wgmma_wait_has_no_early_ordinary_access e _ _ _ _ ((hsafe.2.1 lane register hreg).2)

end ExecutionGraph
end PTX.Model
