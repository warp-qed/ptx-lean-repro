import Common.Proof.Execution.Collectives.CpAsyncOrdinaryDataRules
import Kernels.AmpereTiledMatmul.WitnessInputReadValueProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Recover the chosen real copy payload from the actual interpreter
evidence; no enabled-memory-law or consistency premise is used. -/
theorem a_actual_copy_payload (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (state : MachineState)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (nextQuery : Nat)
    (query : state.query=26*slice.val)
    (data : state.CpAsyncDataEvidence (geometry p) c.thread (memory p) (chosenOracle p c tail)
      copyAInstruction (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      ((sharedACopy p c.thread).setWidth 64) 16 read write nextQuery) :
    ∃ access,read=some access ∧ InputByteRead p c.initial access ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        ((sharedACopy p c.thread).setWidth 64) (aPayload p c slice) 16=.ok write := by
  obtain ⟨payload,access,_,_,readOracle,readMade,readEq,_,writeMade⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source state (geometry p) c.thread (memory p)
      (chosenOracle p c tail) copyAInstruction _ _ 16 (by decide) read write nextQuery data (by rfl)
  have expected : MachineState.readOracleBytes (chosenOracle p c tail) state.query 16 (by decide)=
      .ok (aPayload p c slice):=by
    rw [query]
    unfold MachineState.readOracleBytes
    rw [chosen_a_bytes]
    rfl
  have payloadEq : payload=aPayload p c slice:=Except.ok.inj (readOracle.symm.trans expected)
  subst payload
  refine ⟨access,readEq,a_source_input_byte p c slice access readMade,?_⟩
  change MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
    ((sharedACopy p c.thread).setWidth 64)
    ⟨(aPayload p c slice).size,(aPayload p c slice).positive,
      paddedBytes (aPayload p c slice).bytes (aPayload p c slice).size⟩ 16=.ok write at writeMade
  rw [full_payload_padding] at writeMade
  exact writeMade

/-- Recover the chosen real copy payload from the actual interpreter
evidence; no enabled-memory-law or consistency premise is used. -/
theorem b_actual_copy_payload (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (state : MachineState)
    (read : Option (MemoryAccess SymbolicByte)) (write : MemoryAccess SymbolicByte) (nextQuery : Nat)
    (query : state.query=1+26*slice.val)
    (data : state.CpAsyncDataEvidence (geometry p) c.thread (memory p) (chosenOracle p c tail)
      copyBInstruction (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      ((sharedBCopy p c.thread).setWidth 64) 8 read write nextQuery) :
    ∃ access,read=some access ∧ InputByteRead p c.initial access ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        ((sharedBCopy p c.thread).setWidth 64) (bPayload p c slice) 8=.ok write := by
  obtain ⟨payload,access,_,_,readOracle,readMade,readEq,_,writeMade⟩:=
    MachineState.CpAsyncDataEvidence.positive_ordinary_source state (geometry p) c.thread (memory p)
      (chosenOracle p c tail) copyBInstruction _ _ 8 (by decide) read write nextQuery data (by rfl)
  have expected : MachineState.readOracleBytes (chosenOracle p c tail) state.query 8 (by decide)=
      .ok (bPayload p c slice):=by
    rw [query]
    unfold MachineState.readOracleBytes
    rw [chosen_b_bytes]
    rfl
  have payloadEq : payload=bPayload p c slice:=Except.ok.inj (readOracle.symm.trans expected)
  subst payload
  refine ⟨access,readEq,b_source_input_byte p c slice access readMade,?_⟩
  change MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
    ((sharedBCopy p c.thread).setWidth 64)
    ⟨(bPayload p c slice).size,(bPayload p c slice).positive,
      paddedBytes (bPayload p c slice).bytes (bPayload p c slice).size⟩ 8=.ok write at writeMade
  rw [full_payload_padding] at writeMade
  exact writeMade

#print axioms a_actual_copy_payload
#print axioms b_actual_copy_payload
end AmpereTiledMatmul.Witness
