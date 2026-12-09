import Common.Proof.Execution.Collectives.WgmmaDataRules
import Kernels.HopperMatmulParam.OutputStoreProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The actual final WGMMA result registers survive optional refill and the
backedge. Their values are not yet identified with the matrix product. -/
theorem IterationSnapshot.final_accumulators {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    ∀ element : Fin 4,snapshot.final.registers (30+element.val)=
      some (.real .f32 (snapshot.computed.data.result element)) := by
  intro element
  have n6 : 30+element.val≠6 := by omega
  have n3 : 30+element.val≠3 := by omega
  have n2 : 30+element.val≠2 := by omega
  have n9 : 30+element.val≠9 := by omega
  have n10 : 30+element.val≠10 := by omega
  change (loopBackedge counter tripCount snapshot.refilled).registers (30+element.val)=_
  rw [loop_backedge_register_frame counter tripCount snapshot.refilled (30+element.val) n6 n3,
    snapshot.refillRegisters,
    refill_dispatch_register_frame counter tripCount producer snapshot.computed.final
      (30+element.val) n2 n9 n10]
  change snapshot.computed.issued.registers (30+element.val)=_
  rw [←multiply_destination element,snapshot.computed.valid.nextState]
  exact snapshot.computed.data.result_register (descriptorPrefix counter snapshot.computed.waited 5)
    (geometry p) thread snapshot.computed.valid.distinct element

theorem LoopTrace.final_accumulators {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    ∃ values : Fin 4 → ℝ,∀ element,final.registers (30+element.val)=some (.real .f32 (values element)) := by
  induction trace with
  | finish snapshot exit=>exact ⟨snapshot.computed.data.result,snapshot.final_accumulators⟩
  | advance snapshot again tail ih=>exact ih

#print axioms IterationSnapshot.final_accumulators
#print axioms LoopTrace.final_accumulators
end HopperMatmulParam
