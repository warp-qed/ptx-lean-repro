import Kernels.AmpereTiledMatmul.WitnessHistoryProof

namespace AmpereTiledMatmul.Witness
open PTX.Model
open Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem output_pointer_aligned (p : Params) (c : ActiveInput p) (i : Fin 4) :
    (outputStoreAddress p c.thread i).toNat%4=0 := by
  have inside:=output_element_in_bounds p c.initial c.a c.b c.pre c.thread c.active i
  have positive : 0<p.elements .c:=by
    change 0<p.m.toNat*p.n.toNat
    omega
  have aligned : p.c.toNat%4=0:=c.pre.aligned .c positive
  rw [(output_store_address_nat p c.initial c.a c.b c.pre c.thread c.active i).1]
  omega

theorem output_access_exists (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (i : Fin 4) :
    ∃ access : MemoryAccess SymbolicByte,
      MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
        (outputStoreAddress p c.thread i) (outputStorePayload last i) 4=.ok access ∧
      access.footprint.space=.global p.launch.device := by
  obtain ⟨access,made,space,_⟩:=global_access_exists p c.thread
    (outputStoreAddress p c.thread i) (outputStorePayload last i) (output_pointer_aligned p c i)
    (by
      change (outputStoreAddress p c.thread i).toNat+4≤2^64
      rw [(output_store_address_nat p c.initial c.a c.b c.pre c.thread c.active i).1]
      exact (output_store_address_nat p c.initial c.a c.b c.pre c.thread c.active i).2)
    (by
      intro byte
      rw [output_store_byte_layout p c.initial c.a c.b c.pre c.thread c.active i byte]
      rfl)
  exact ⟨access,made,space⟩

noncomputable def outputAccess (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (i : Fin 4) :
    MemoryAccess SymbolicByte:=Classical.choose (output_access_exists p c last i)

theorem output_access_valid (p : Params) (c : ActiveInput p) (last : Fin 4 → ℝ) (i : Fin 4) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
      (outputStoreAddress p c.thread i) (outputStorePayload last i) 4=.ok (outputAccess p c last i) ∧
    (outputAccess p c last i).footprint.space=.global p.launch.device :=
  Classical.choose_spec (output_access_exists p c last i)

def storeNext (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (access : MemoryAccess SymbolicByte) : MachineState:=
  (s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance

/-- A successful original store is constructed using the original Pre and
actual scalar/address registers, independently of any Complete premise. -/
theorem eval_output_store (p : Params) (c : ActiveInput p) (s : MachineState)
    (last : Fin 4 → ℝ) (i : Fin 4)
    (first : s.registers 37=some (.bits 64 (outputFirstAddress p c.thread p.n p.c)))
    (second : s.registers 38=some (.bits 64 (outputSecondAddress p c.thread p.n p.c)))
    (accumulators : ∀ j : Fin 4,s.registers (49+j.val)=some (.real .f32 (last j))) :
    s.evalStore (geometry p) c.thread (memory p) (outputStoreInstruction i)=
      .ok (storeNext p c.thread s (outputAccess p c last i)) := by
  have pointer : s.memoryPointer (geometry p) c.thread (outputStoreInstruction i).address=
      .ok (outputStoreAddress p c.thread i):=by
    fin_cases i <;>
      simp [outputStoreInstruction,outputStoreAddress,MachineState.memoryPointer,
        MachineState.operand,MachineState.pointerBits,first,second,pure,Except.pure,bind,Except.bind]
  have operand : s.operand (geometry p) c.thread (outputStoreInstruction i).value=
      .ok (.real .f32 (last i)):=by
    simp [outputStoreInstruction,MachineState.operand,accumulators i]
  have made:=(output_access_valid p c last i).1
  have space:=(output_access_valid p c last i).2
  change MachineState.makeMemoryAccess (memory p) ((geometry p).threadId c.thread) .global
    (outputStoreAddress p c.thread i) ⟨4,by decide,realBytes .f32 (last i)⟩ 4=
      .ok (outputAccess p c last i) at made
  have parametersWritable : MachineState.checkEntryParameterWrite (memory p) ((geometry p).threadId c.thread)
      (outputAccess p c last i).footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl,space]
  simp only [MachineState.evalStore]
  rw [pointer]
  simp only [bind,Except.bind]
  rw [operand]
  simp [parametersWritable,outputStoreInstruction,MachineState.requireTransferType,ScalarType.acceptsRegister,MachineState.requireType,ScalarType.accepts,encodeMemoryValue,
    FloatFormat.bytes,made,space,ordinaryStoreWritable,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,storeNext,
    pure,bind,Except.bind,Except.pure,Except.mapError]

#print axioms output_pointer_aligned
#print axioms output_access_exists
#print axioms eval_output_store
end AmpereTiledMatmul.Witness
