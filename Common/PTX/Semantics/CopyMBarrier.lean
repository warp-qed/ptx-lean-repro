import Common.PTX.Semantics.MBarrierMachine
import Common.PTX.Syntax.AsyncTypes

namespace PTX.Model

structure CopyMBarrierInstruction where
  space : AddressSpace
  address : MemoryOperand
  noIncrement : Bool

namespace MachineState

/-- cp.async.mbarrier.arrive has two distinct effects when .noinc is absent:
a synchronous pending-count increment, then an asynchronous arrive-on after
prior cp.async operations finish. The latter is never in the issuer's po. -/
noncomputable def evalCopyMBarrier (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : CopyMBarrierInstruction) : Except MachineFault MachineState := do
  if spec.space != .generic && spec.space != .sharedCTA then
    throw (.memory "cp.async.mbarrier.arrive requires generic/shared::cta addressing")
  let check : MBarrierInstruction :=
    ⟨spec.space, spec.address, .relaxed, .cta, .invalidate⟩
  let address ← s.mbarrierAddress geometry thread environment check
  let issuer := geometry.threadId thread
  let increment := !spec.noIncrement
  let issue : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 0, 0⟩
      kind := .asyncIssue ⟨⟨issuer, s.instruction, 0⟩,
        .copyMBarrier address increment⟩ }
  let reserve : List (Event SymbolicByte) := if increment then
    [{ origin := .program ⟨issuer, s.instruction, 1, 1⟩
       kind := .mbarrier ⟨address, .relaxed, .cta,
         .update (.expectArrival 1) none⟩ }]
    else []
  let arrival : Event SymbolicByte :=
    { origin := .asynchronous issuer s.instruction 0 0
      kind := .mbarrier ⟨address, .relaxed, .cta,
        .update (.arrive 1 false 0 false) none⟩ }
  let next : MachineState :=
    { s with events := s.events ++ [issue] ++ reserve ++ [arrival] }
  return next.advance

end MachineState
end PTX.Model
