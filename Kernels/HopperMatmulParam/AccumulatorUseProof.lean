import Kernels.HopperMatmulParam.SnapshotControlProof
import Common.Proof.Execution.State.RegisterFootprintBounds
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 20000000
set_option maxRecDepth 65536

def accumulatorOrdinarySites : List Nat := [19,20,21,22,63,64,65,66]

noncomputable def sourceOrdinaryReads (pc : Nat) : List Register :=
  match program[pc]? with | some instruction=>instruction.ordinaryReadUpper | none=>[]
noncomputable def sourceOrdinaryWrites (pc : Nat) : List Register :=
  match program[pc]? with | some instruction=>instruction.ordinaryWriteUpper | none=>[]

/-- Source-wide conservative classification. Every state-dependent ordinary
read/write is included in these upper bounds; WGMMA's async accumulator access
is handled by its own protocol. No loop unrolling is used. -/
theorem accumulator_ordinary_sites :
    ∀ (pc : Fin 68) (element : Fin 4),
      (30+element.val∈sourceOrdinaryReads pc.val ∨ 30+element.val∈sourceOrdinaryWrites pc.val) →
        pc.val∈accumulatorOrdinarySites := by decide

theorem ordinary_accumulator_touch_site (pc : Fin 68) (element : Fin 4)
    (instruction : Instruction) (state : MachineState)
    (fetch : program[pc.val]?=some instruction)
    (touch : 30+element.val∈(instruction.ordinaryRegisterFootprint state).reads ∨
      30+element.val∈(instruction.ordinaryRegisterFootprint state).writes) :
    pc.val∈accumulatorOrdinarySites := by
  apply accumulator_ordinary_sites pc element
  rcases touch with read | write
  · left
    simpa only [sourceOrdinaryReads,fetch] using ordinary_read_mem_upper instruction state (30+element.val) read
  · right
    simpa only [sourceOrdinaryWrites,fetch] using ordinary_write_mem_upper instruction state (30+element.val) write

theorem loop_region_no_ordinary_accumulator_touch (pc : Fin 68) (element : Fin 4)
    (instruction : Instruction) (state : MachineState)
    (fetch : program[pc.val]?=some instruction) (lower : 23≤pc.val) (upper : pc.val≤53) :
    30+element.val∉(instruction.ordinaryRegisterFootprint state).reads ∧
    30+element.val∉(instruction.ordinaryRegisterFootprint state).writes := by
  have notSite : pc.val∉accumulatorOrdinarySites := by
    simp only [accumulatorOrdinarySites,List.mem_cons,List.not_mem_nil,or_false]
    omega
  constructor
  · intro h;exact notSite (ordinary_accumulator_touch_site pc element instruction state fetch (Or.inl h))
  · intro h;exact notSite (ordinary_accumulator_touch_site pc element instruction state fetch (Or.inr h))

#print axioms accumulator_ordinary_sites
#print axioms ordinary_accumulator_touch_site
#print axioms loop_region_no_ordinary_accumulator_touch
end HopperMatmulParam
