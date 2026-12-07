import Kernels.HopperMatmulParam.WitnessRefillPairFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def RefillDataAccessFacts (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (producer : Bool)
    (state final : MachineState) : Prop :=
  ∀ active : (refillFlag counter p.slices && producer)=true,
    ∃ (bound : counter.toNat+2 < p.slices.toNat) (first second : MachineState),
      first=expectResult p thread (stageIndex counter) (refillDispatch counter p.slices producer state) ∧
      TmaTransfer p initial thread O (refillTmaSpec 0) first second ∧
      TmaTransfer p initial thread O (refillTmaSpec 1) second final ∧
      TransferAccessFacts p initial thread first second (refillTmaSpec 0)
        ⟨counter.toNat+2,bound⟩ (stageIndex counter) 0
        (fun element=>matrixCopyPayload p initial (counter.toNat+2) 0 element.val) ∧
      TransferAccessFacts p initial thread second final (refillTmaSpec 1)
        ⟨counter.toNat+2,bound⟩ (stageIndex counter) 1
        (fun element=>matrixCopyPayload p initial (counter.toNat+2) 1 element.val)

theorem refill_data_access_facts
    (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32) (producer : Bool)
    (state final : MachineState) (data : RefillData p initial thread O counter p.slices producer state final)
    (pc : state.pc=43) (before : counter.toNat < p.slices.toNat)
    (mapRegisters : ∀ role : Fin 2,state.registers (20+role.val)=
      some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))))
    (destinationRegisters : ∀ role : Fin 2,state.registers (11+role.val)=some (.bits 32 (stageDataWord counter role)))
    (tail : Oracle)
    (atQuery : ∀ offset,O (state.query+offset)=refillIterationOracle p counter producer
      (fun role element=>matrixCopyPayload p initial (counter.toNat+2) role element.val) tail offset) :
    RefillDataAccessFacts p initial thread O counter producer state final := by
  intro active
  rcases data with ⟨enabled,first,second,firstEq,da,db⟩ | ⟨disabled,unchanged⟩
  · let dispatched := refillDispatch counter p.slices producer state
    have frame := refill_dispatch_frame counter p.slices producer state pc
    have flag : refillFlag counter p.slices=true := by
      cases actual : refillFlag counter p.slices <;> simp_all
    have range := pre_slice_bound p initial a b pre
    have bound : counter.toNat+2 < p.slices.toNat :=
      (refill_continues_nat counter p.slices range before).mp flag
    let slice : Fin p.slices.toNat := ⟨counter.toNat+2,bound⟩
    have maps : ∀ role : Fin 2,dispatched.registers (20+role.val)=
        some (.bits 64 (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))) := by
      intro role
      have small:=role.isLt
      exact (refill_dispatch_register_frame counter p.slices producer state (20+role.val)
        (show (20+role.val:Nat)≠2 by omega)
        (show (20+role.val:Nat)≠9 by omega) (show (20+role.val:Nat)≠10 by omega)).trans (mapRegisters role)
    have destinations : ∀ role : Fin 2,dispatched.registers (11+role.val)=
        some (.bits 32 (stageDataWord counter role)) :=
      fun role=>(refill_dispatch_pointer_register counter p.slices producer state role).trans (destinationRegisters role)
    have xRegister : dispatched.registers 10=some (.bits 32 (BitVec.ofNat 32 (16*slice.val))) := by
      have actual := active_refill_x_register counter p.slices producer state active
      rw [refill_x_word counter p.slices range before] at actual
      exact actual
    have queries : ∀ offset,O (dispatched.query+offset)=refillOracle
        (fun role element=>matrixCopyPayload p initial slice.val role element.val) tail offset := by
      intro offset
      have sameQuery : dispatched.query=state.query := frame.2.2.1
      rw [sameQuery]
      simpa only [refillIterationOracle,active,↓reduceIte,slice] using atQuery offset
    have actualA := da
    rw [firstEq] at actualA
    have facts := refill_pair_transfer_access_facts p initial a b pre thread O counter slice
      dispatched second final actualA db maps xRegister destinations tail queries
    refine ⟨bound,first,second,firstEq,da,db,?_,facts.2.1⟩
    simpa only [firstEq,slice,dispatched] using facts.1
  · rw [disabled] at active
    cases active

#print axioms refill_data_access_facts
end HopperMatmulParam.Witness
