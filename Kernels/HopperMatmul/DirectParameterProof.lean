import Kernels.HopperMatmul.ParameterFoundationProof
import Common.PTX.ParameterInputRules
import Common.PTX.MemoryDataRules

namespace HopperMatmul
open PTX.Model
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def slotAddress (p : Params) (slot : ParameterSlot) : ByteAddress :=
  ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot)⟩

theorem parameter_image_byte (p : Params) (slot : ParameterSlot)
    (i : Fin (parameterArguments p slot).encoded.size) :
    (memory p).entryParameters
      ⟨(slotAddress p slot).space,(slotAddress p slot).offset+BitVec.ofNat 64 i.val⟩=
      some ((parameterArguments p slot).encoded.bytes i) := by
  fin_cases slot <;> fin_cases i <;>
    simp [memory,EntryParameters.imageOfBytes,slotAddress,parameterArguments,parameterByte,
      slotOffset,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits,integerBytes,bitBytes,
      Fin.cases,Fin.cast_refl,BitVec.cast_eq]
  all_goals rfl

theorem direct_parameter_bytes (p : Params) (slot : ParameterSlot) :
    EntryParameters.readBytes (memory p).entryParameters (slotAddress p slot)
      (parameterArguments p slot).encoded.size (parameterArguments p slot).encoded.positive=
      some (parameterArguments p slot).encoded :=
  EntryParameters.readBytes_of_image _ _ _
    (by rw [(parameterArguments p slot).size];fin_cases slot <;> simp [slotAddress,slotOffset,slotSize]) (parameter_image_byte p slot)

theorem direct_parameter_value (p : Params) (slot : ParameterSlot) :
    EntryParameters.readValue (memory p).entryParameters (slotAddress p slot) (slotType slot)=
      some ((parameterArguments p slot).value,(parameterArguments p slot).encoded) := by
  have shape : EntryParameters.storageShape (slotType slot)=
      some ⟨(parameterArguments p slot).encoded.size,(parameterArguments p slot).encoded.positive⟩ := by
    fin_cases slot <;> rfl
  have decoded : EntryParameters.decodePayload (slotType slot) (parameterArguments p slot).encoded=
      some (parameterArguments p slot).value := by
    fin_cases slot <;> exact EntryParameters.decodePayload_unsigned _ _
  unfold EntryParameters.readValue
  rw [shape]
  dsimp only [bind,Option.bind]
  rw [direct_parameter_bytes]
  dsimp only [bind,Option.bind]
  rw [decoded]
  rfl

theorem direct_parameter_source (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (query : Nat) (slot : ParameterSlot) :
    MachineState.readLoadValue (memory p) ((geometry p).threadId thread) O query .param
      (BitVec.ofNat 64 (slotOffset slot)) (slotType slot)=.ok (parameterArguments p slot).value := by
  have resolved : (memory p).addressing.resolve ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot))=some (slotAddress p slot) := by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId,slotAddress]
  simp only [MachineState.readLoadValue,↓reduceIte,resolved,bind,Except.bind,pure,Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters (slotAddress p slot) (slotType slot) with
    | some (value,_)=>Except.ok value
    | none=>Except.error (MachineFault.memory "missing or malformed kernel launch parameter"))=_
  rw [direct_parameter_value]

/-- Actual source ld.param, for ANY oracle. No Consistent, Complete,
EnabledMemoryLaws, noMixed or correct-oracle assumption occurs. -/
theorem actual_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (O : Oracle) :
    s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=
      .ok (parameterResult p thread s slot (parameterArguments p slot).value
        (parameterArguments p slot).encoded (parameterArguments p slot).size) := by
  have access:=parameter_access_valid p thread slot (parameterArguments p slot).encoded
    (parameterArguments p slot).size
  have small : (parameterArguments p slot).encoded.size≤8 := by
    rw [(parameterArguments p slot).size]
    fin_cases slot <;> decide
  have notWide : ¬8<(parameterArguments p slot).encoded.size:=by omega
  have pointer : s.memoryPointer (geometry p) thread (parameterLoad slot).address=
      .ok (BitVec.ofNat 64 (slotOffset slot)) := by
    change Except.ok ((BitVec.ofNat 64 (slotOffset slot)).setWidth 64+0)=_
    simp
  simp only [MachineState.evalLoad]
  rw [pointer]
  simp [parameterLoad,direct_parameter_source,(parameterArguments p slot).encoding,notWide,access,
    ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,MemoryAttributes.wellFormed,
    parameterResult,MachineState.loadNextQuery,MachineState.emitMemory,MachineState.advance,MachineState.write,
    pure,bind,Except.bind,Except.pure]

theorem successful_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (slot : ParameterSlot) (O : Oracle)
    (success : s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=.ok next) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot),
      value=(parameterArguments p slot).value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      next=parameterResult p thread s slot value encoded size := by
  let arg:=parameterArguments p slot
  exact ⟨arg.value,arg.encoded,arg.size,rfl,arg.typed,arg.encoding,
    Except.ok.inj (success.symm.trans (actual_parameter_load p thread s slot O))⟩

theorem source_parameter_fetch (slot : ParameterSlot) :
    program[slot.val]?=some ⟨none,.load (parameterLoad slot)⟩ := by
  fin_cases slot <;> rfl

theorem parameter_prefix_frame (p : Params) (thread : ThreadCoord (geometry p))
    (arguments : ∀ slot,ParameterArgument slot) (count : Nat) (bound : count≤4) :
    (parameterPrefix p thread arguments count).pc=count ∧
    (parameterPrefix p thread arguments count).status=.running ∧
    (parameterPrefix p thread arguments count).query=0 ∧
    (parameterPrefix p thread arguments count).instruction=count+1 := by
  induction count with
  | zero=>exact ⟨rfl,rfl,rfl,rfl⟩
  | succ count ih=>
    obtain ⟨pc,status,query,clock⟩:=ih (by omega)
    have low : count<4:=by omega
    simp only [parameterPrefix,low,↓reduceDIte,parameterResult,MachineState.write,
      MachineState.advance,MachineState.emitMemory]
    exact ⟨congrArg (·+1) pc,status,query,congrArg (·+1) clock⟩

/-- All four actual parameter instructions execute deterministically, retaining
their real events while leaving the external-query cursor at ZERO. -/
theorem actual_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    ∀ count,count≤4 → runState p profile thread O count=
      parameterPrefix p thread (parameterArguments p) count := by
  intro count
  induction count with
  | zero=>intro _;rfl
  | succ count ih=>
    intro bound
    have low : count<4:=by omega
    let slot : ParameterSlot:=⟨count,low⟩
    let start:=parameterPrefix p thread (parameterArguments p) count
    obtain ⟨pc,status,query,clock⟩:=parameter_prefix_frame p thread (parameterArguments p) count (by omega)
    have load:=actual_parameter_load p thread start slot O
    have fetch : program[count]?=some ⟨none,.load (parameterLoad slot)⟩:=source_parameter_fetch slot
    change MachineState.tick program (geometry p) thread profile (memory p) O
      (runState p profile thread O count)=_
    rw [ih (by omega)]
    simp only [parameterPrefix,low,↓reduceDIte]
    change MachineState.tick program (geometry p) thread profile (memory p) O start=_
    change start.pc=count at pc
    change start.status=.running at status
    simp only [MachineState.tick,status,pc,fetch,MachineState.step,MachineState.evalOpcode,load]
    rfl

theorem parameter_prefix_register (p : Params) (thread : ThreadCoord (geometry p))
    (arguments : ∀ slot,ParameterArgument slot) (slot : ParameterSlot) :
    (parameterPrefix p thread arguments 4).registers (slotDst slot)=some (arguments slot).value := by
  fin_cases slot <;> simp [parameterPrefix,parameterResult,MachineState.write,
    MachineState.advance,MachineState.emitMemory,MachineState.initial,slotDst,PTX.put]

theorem actual_parameter_register (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (slot : ParameterSlot) :
    (runState p profile thread O 4).registers (slotDst slot)=some (parameterArguments p slot).value := by
  rw [actual_parameter_prefix p profile thread O 4 (by decide),parameter_prefix_register]


/-- A deterministic prefix, including its real successful loads. Completion
is retained only for callers classifying completed traces; it does not supply
parameter values or constrain the oracle. -/
theorem complete_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (_hexit : (runState p profile thread O steps).status=.exited)
    (count : Nat) (hc : count≤4) :
    (runState p profile thread O count).pc=count ∧
    (runState p profile thread O count).status=.running ∧
    (runState p profile thread O count).query=0 ∧
    (runState p profile thread O count).instruction=count+1 ∧
    ∀ slot : ParameterSlot,slot.val<count →
      ∃ next,
        (runState p profile thread O slot.val).evalLoad (geometry p) thread (memory p)
          O (parameterLoad slot)=.ok next ∧
        runState p profile thread O (slot.val+1)=next := by
  rw [actual_parameter_prefix p profile thread O count hc]
  obtain ⟨pc,status,query,clock⟩:=parameter_prefix_frame p thread (parameterArguments p) count hc
  refine ⟨pc,status,query,clock,?_⟩
  intro slot before
  refine ⟨parameterPrefix p thread (parameterArguments p) (slot.val+1),?_,?_⟩
  · rw [actual_parameter_prefix p profile thread O slot.val (by omega)]
    simpa only [parameterPrefix,slot.isLt,↓reduceDIte] using
      actual_parameter_load p thread (parameterPrefix p thread (parameterArguments p) slot.val) slot O
  · exact actual_parameter_prefix p profile thread O (slot.val+1) (by omega)

/-- Normal form with fixed launch arguments, never oracle-slot equations. -/
theorem complete_parameter_normal_form (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (_hexit : (runState p profile thread O steps).status=.exited) :
    ∃ arguments : ∀ slot,ParameterArgument slot,
      (∀ slot,(arguments slot).value=(parameterArguments p slot).value) ∧
      ∀ count,count≤4 → runState p profile thread O count=parameterPrefix p thread arguments count :=
  ⟨parameterArguments p,fun _=>rfl,actual_parameter_prefix p profile thread O⟩


theorem parameter_argument_value_injective {slot : ParameterSlot}
    (left right : ParameterArgument slot) (value : left.value=right.value) : left=right := by
  rcases left with ⟨lv,le,ls,lt,lc⟩
  rcases right with ⟨rv,re,rs,rt,rc⟩
  change lv=rv at value
  cases value
  have encoded : le=re:=Option.some.inj (lc.symm.trans rc)
  cases encoded
  rfl

#print axioms parameter_image_byte
#print axioms direct_parameter_bytes
#print axioms direct_parameter_value
#print axioms direct_parameter_source
#print axioms actual_parameter_load
#print axioms actual_parameter_prefix
#print axioms actual_parameter_register
end HopperMatmul
