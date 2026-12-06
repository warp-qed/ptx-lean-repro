import Kernels.HopperMatmulParam.ComputeSnapshotProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

structure LoopInputs (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState) : Prop where
  counterValue : s.registers 6=some (.bits 32 counter)
  tripValue : s.registers 4=some (.bits 32 tripCount)
  producerValue : s.registers 0=some (.predicate producer)

def stableRegister (slot : Fin 6) : Register :=
  [0,4,5,20,21,22][slot.val]'(by exact slot.isLt)
def stableHeldSlot (slot : Fin 6) : Fin 8 :=
  match slot.val with | 0=>0 | 1=>1 | 2=>2 | 3=>5 | 4=>6 | _=>7

theorem held_stable_slot (slot : Fin 6) : heldRegister (stableHeldSlot slot)=stableRegister slot := by
  fin_cases slot <;> rfl

theorem stage_stable_register (counter : BitVec 32) (s : MachineState) (slot : Fin 6) :
    (stagePrefix counter s 8).registers (stableRegister slot)=s.registers (stableRegister slot) := by
  fin_cases slot <;>
    simp [stableRegister,stagePrefix,stageDst,stageValue,MachineState.write,MachineState.advance,PTX.put]

theorem compute_loop_inputs {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter tripCount : BitVec 32} {producer : Bool} {s : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter s) (inputs : LoopInputs counter tripCount producer s)
    (held : ∀ slot,snapshot.final.registers (heldRegister slot)=
      (stagePrefix counter s 8).registers (heldRegister slot)) :
    LoopInputs counter tripCount producer snapshot.final ∧
    snapshot.final.registers 13=some (.bits 32 (barrierWord counter)) ∧
    ∀ slot,snapshot.final.registers (stableRegister slot)=s.registers (stableRegister slot) := by
  have hc : snapshot.final.registers 6=s.registers 6 :=
    (held 3).trans (stage_preserves_counter counter s)
  have ht : snapshot.final.registers 4=s.registers 4 :=
    (held 1).trans (stage_stable_register counter s 1)
  have hp : snapshot.final.registers 0=s.registers 0 :=
    (held 0).trans (stage_stable_register counter s 0)
  refine ⟨⟨hc.trans inputs.counterValue,ht.trans inputs.tripValue,hp.trans inputs.producerValue⟩,
    (held 4).trans (stage_registers counter s).2.2.2.2,?_⟩
  intro slot
  rw [←held_stable_slot slot]
  exact (held (stableHeldSlot slot)).trans (by
    rw [held_stable_slot];exact stage_stable_register counter s slot)

theorem refill_loop_inputs (counter tripCount : BitVec 32) (producer : Bool)
    (s final : MachineState) (inputs : LoopInputs counter tripCount producer s)
    (registers : final.registers=(refillDispatch counter tripCount producer s).registers) :
    LoopInputs counter tripCount producer final ∧
    ∀ slot,final.registers (stableRegister slot)=s.registers (stableRegister slot) := by
  have unchanged (r : Register) (n2 : r≠2) (n9 : r≠9) (n10 : r≠10) :
      final.registers r=s.registers r := by
    rw [registers]
    exact refill_dispatch_register_frame counter tripCount producer s r n2 n9 n10
  refine ⟨⟨(unchanged 6 (by decide) (by decide) (by decide)).trans inputs.counterValue,
    (unchanged 4 (by decide) (by decide) (by decide)).trans inputs.tripValue,
    (unchanged 0 (by decide) (by decide) (by decide)).trans inputs.producerValue⟩,?_⟩
  intro slot
  exact unchanged (stableRegister slot) (by fin_cases slot <;> decide)
    (by fin_cases slot <;> decide) (by fin_cases slot <;> decide)

theorem backedge_loop_inputs (counter tripCount : BitVec 32) (producer : Bool)
    (s : MachineState) (inputs : LoopInputs counter tripCount producer s) :
    LoopInputs (nextCounter counter) tripCount producer (loopBackedge counter tripCount s) ∧
    ∀ slot,(loopBackedge counter tripCount s).registers (stableRegister slot)=s.registers (stableRegister slot) := by
  have hc : (loopBackedge counter tripCount s).registers 6=some (.bits 32 (nextCounter counter)) := by
    cases flag : loopFlag counter tripCount <;>
      simp [loopBackedge,loopCompare,loopIncrement,flag,MachineState.write,MachineState.advance,PTX.put]
  refine ⟨⟨hc,(loop_backedge_register_frame counter tripCount s 4 (by decide) (by decide)).trans inputs.tripValue,
    (loop_backedge_register_frame counter tripCount s 0 (by decide) (by decide)).trans inputs.producerValue⟩,?_⟩
  intro slot
  exact loop_backedge_register_frame counter tripCount s (stableRegister slot)
    (by fin_cases slot <;> decide) (by fin_cases slot <;> decide)

#print axioms held_stable_slot
#print axioms stage_stable_register
#print axioms compute_loop_inputs
#print axioms refill_loop_inputs
#print axioms backedge_loop_inputs
end HopperMatmulParam
