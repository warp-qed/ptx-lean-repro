import Kernels.AmpereTiledMatmul.WitnessDestinationProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem full_payload_padding (payload : EncodedScalar) :
    paddedBytes payload.bytes payload.size=payload.bytes := by
  funext i
  simp [paddedBytes,i.isLt]

theorem chosen_a_bytes (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) :
    chosenOracle p c tail (26*slice.val)=.bytes 16 (aPayload p c slice).bytes := by
  simpa [cycleAnswer,aPayload] using chosen_cycle p c tail slice ⟨0,by decide⟩

theorem chosen_b_bytes (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) :
    chosenOracle p c tail (1+26*slice.val)=.bytes 8 (bPayload p c slice).bytes := by
  have index : 26*slice.val+1=1+26*slice.val:=by omega
  simpa [cycleAnswer,bPayload,index] using chosen_cycle p c tail slice ⟨1,by decide⟩

/-- Positive actual evaluation of A's original copy instruction. The chosen
payload is original initial memory; no completed/consistent execution is assumed. -/
theorem eval_a_copy (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (counter : Word) (accumulator : Fin 4 → ℝ)
    (regs : LoopRegisters p c.thread (inputs p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      counter accumulator s)
    (query : s.query=26*slice.val) :
    ∃ read write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
        (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val) (aPayload p c slice) 16=.ok read ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        ((sharedACopy p c.thread).setWidth 64) (aPayload p c slice) 16=.ok write ∧
      s.evalCpAsync (geometry p) c.thread (memory p) (chosenOracle p c tail) copyAInstruction=
        .ok ({s with query:=s.query+1,events:=s.events++
          cpAsyncEvents ((geometry p).threadId c.thread) s.instruction (some read) write}.advance) := by
  obtain ⟨read,hread,_⟩:=a_read_access_exists p c slice
  obtain ⟨write,hwrite,_⟩:=a_write_access_exists p c slice
  refine ⟨read,write,hread,hwrite,?_⟩
  have source : s.memoryPointer (geometry p) c.thread copyAInstruction.source=
      .ok (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val):=by
    simp [copyAInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,regs.aSource,pure,Except.pure,bind,Except.bind]
  have destination : s.memoryPointer (geometry p) c.thread copyAInstruction.destination=
      .ok ((sharedACopy p c.thread).setWidth 64):=by
    simp [copyAInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,regs.aCopy,pure,Except.pure,bind,Except.bind]
  have oracleRead : MachineState.readOracleBytes (chosenOracle p c tail) s.query 16 (by decide)=
      .ok (aPayload p c slice):=by
    rw [query]
    unfold MachineState.readOracleBytes
    rw [chosen_a_bytes]
    rfl
  have writePadded : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
      .sharedCTA ((sharedACopy p c.thread).setWidth 64)
      ⟨16,by decide,paddedBytes (aPayload p c slice).bytes 16⟩ 16=.ok write:=by
    change MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
      .sharedCTA ((sharedACopy p c.thread).setWidth 64)
      ⟨16,by decide,paddedBytes (aPayload p c slice).bytes (aPayload p c slice).size⟩ 16=.ok write
    rw [full_payload_padding]
    exact hwrite
  exact MachineState.evalCpAsync_nonempty s (geometry p) c.thread (memory p) (chosenOracle p c tail)
    copyAInstruction _ _ 16 (by decide) (aPayload p c slice) read write rfl
    source destination rfl (by decide) (by rfl) oracleRead hread writePadded

theorem eval_b_copy (p : Params) (c : ActiveInput p) (tail : Oracle)
    (slice : Fin (p.k.toNat/16)) (s : MachineState) (counter : Word) (accumulator : Fin 4 → ℝ)
    (regs : LoopRegisters p c.thread (inputs p)
      (pointerAt (aCopySource p c.thread p.n p.k p.a) slice.val)
      (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val)
      counter accumulator s)
    (query : s.query=1+26*slice.val) :
    ∃ read write : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
        (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val) (bPayload p c slice) 8=.ok read ∧
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .sharedCTA
        ((sharedBCopy p c.thread).setWidth 64) (bPayload p c slice) 8=.ok write ∧
      s.evalCpAsync (geometry p) c.thread (memory p) (chosenOracle p c tail) copyBInstruction=
        .ok ({s with query:=s.query+1,events:=s.events++
          cpAsyncEvents ((geometry p).threadId c.thread) s.instruction (some read) write}.advance) := by
  obtain ⟨read,hread,_⟩:=b_read_access_exists p c slice
  obtain ⟨write,hwrite,_⟩:=b_write_access_exists p c slice
  refine ⟨read,write,hread,hwrite,?_⟩
  have source : s.memoryPointer (geometry p) c.thread copyBInstruction.source=
      .ok (pointerAt (bCopySource p c.thread p.n p.k p.b) slice.val):=by
    simp [copyBInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,regs.bSource,pure,Except.pure,bind,Except.bind]
  have destination : s.memoryPointer (geometry p) c.thread copyBInstruction.destination=
      .ok ((sharedBCopy p c.thread).setWidth 64):=by
    simp [copyBInstruction,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,regs.bCopy,pure,Except.pure,bind,Except.bind]
  have oracleRead : MachineState.readOracleBytes (chosenOracle p c tail) s.query 8 (by decide)=
      .ok (bPayload p c slice):=by
    rw [query]
    unfold MachineState.readOracleBytes
    rw [chosen_b_bytes]
    rfl
  have writePadded : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
      .sharedCTA ((sharedBCopy p c.thread).setWidth 64)
      ⟨8,by decide,paddedBytes (bPayload p c slice).bytes 8⟩ 8=.ok write:=by
    change MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread)
      .sharedCTA ((sharedBCopy p c.thread).setWidth 64)
      ⟨8,by decide,paddedBytes (bPayload p c slice).bytes (bPayload p c slice).size⟩ 8=.ok write
    rw [full_payload_padding]
    exact hwrite
  exact MachineState.evalCpAsync_nonempty s (geometry p) c.thread (memory p) (chosenOracle p c tail)
    copyBInstruction _ _ 8 (by decide) (bPayload p c slice) read write rfl
    source destination rfl (by decide) (by rfl) oracleRead hread writePadded

#print axioms chosen_a_bytes
#print axioms chosen_b_bytes
#print axioms eval_a_copy
#print axioms eval_b_copy
end AmpereTiledMatmul.Witness
