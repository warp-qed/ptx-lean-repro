import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.Memory.MemoryAccessRules
import Kernels.HopperMatmulParam.ParameterWindowProof
import Common.PTX.Base.ParameterInputRules
namespace HopperMatmulParam
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

inductive ScalarParameter where
  | output | slices
  deriving DecidableEq, Repr

def ScalarParameter.offset : ScalarParameter → Nat
  | .output=>256 | .slices=>264

def ScalarParameter.width : ScalarParameter → IntegerWidth
  | .output=>.w64 | .slices=>.w32

def ScalarParameter.register : ScalarParameter → Register
  | .output=>22 | .slices=>4

def ScalarParameter.index : ScalarParameter → Nat
  | .output=>2 | .slices=>3

def scalarParameterBits (p : Params) : (slot : ScalarParameter) → BitVec slot.width.bits
  | .output=>p.c | .slices=>p.slices

def scalarParameterPayload (p : Params) (slot : ScalarParameter) : EncodedScalar:=
  encodeInteger slot.width (scalarParameterBits p slot)

def scalarParameterValue (p : Params) (slot : ScalarParameter) : Scalar:=
  .bits slot.width.bits (scalarParameterBits p slot)

def scalarParameterAddress (p : Params) (slot : ScalarParameter) : ByteAddress:=
  ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 slot.offset⟩

def scalarParameterLoad (slot : ScalarParameter) : ScalarLoad:=
  ⟨.unsigned slot.width,.param,⟨.weak,none,.generic⟩,slot.register,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 slot.offset)),0⟩⟩

theorem source_scalar_parameter_fetch (slot : ScalarParameter) :
    program[slot.index]?=some ⟨none,.load (scalarParameterLoad slot)⟩:=by
  cases slot <;> rfl

/-- Actual host C/T bytes in the same268-byte ABI as the by-value maps. -/
theorem scalar_parameter_image (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slot : ScalarParameter) (i : Fin (scalarParameterPayload p slot).size) :
    (memory p initial).entryParameters
      ⟨(scalarParameterAddress p slot).space,
        (scalarParameterAddress p slot).offset+BitVec.ofNat 64 i.val⟩=
      some ((scalarParameterPayload p slot).bytes i):=by
  cases slot with
  | output=>
    change Fin 8 at i
    change (memory p initial).entryParameters
      ⟨.kernelParam p.launch.device p.launch.grid,(256:BitVec 64)+BitVec.ofNat 64 i.val⟩=
      some (integerBytes 8 p.c i)
    have bound:=i.isLt
    have image:=parameter_image_byte p initial a b pre ⟨256+i.val,by omega⟩
    have first : ¬256+i.val<128:=by omega
    have second : ¬256+i.val<256:=by omega
    have third : 256+i.val<264:=by omega
    simpa [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,
      ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits,
      parameterByte,first,second,third,BitVec.ofNat_add,BitVec.cast_eq] using image
  | slices=>
    change Fin 4 at i
    change (memory p initial).entryParameters
      ⟨.kernelParam p.launch.device p.launch.grid,(264:BitVec 64)+BitVec.ofNat 64 i.val⟩=
      some (integerBytes 4 p.slices i)
    have bound:=i.isLt
    have image:=parameter_image_byte p initial a b pre ⟨264+i.val,by omega⟩
    have first : ¬264+i.val<128:=by omega
    have second : ¬264+i.val<256:=by omega
    have third : ¬264+i.val<264:=by omega
    simpa [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,
      ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits,
      parameterByte,first,second,third,BitVec.ofNat_add,BitVec.cast_eq] using image

theorem scalar_parameter_bytes (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slot : ScalarParameter) :
    EntryParameters.readBytes (memory p initial).entryParameters (scalarParameterAddress p slot)
      (scalarParameterPayload p slot).size (scalarParameterPayload p slot).positive=
      some (scalarParameterPayload p slot):=by
  apply EntryParameters.readBytes_of_image
  · cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]
  · exact scalar_parameter_image p initial a b pre slot

theorem scalar_parameter_value (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (slot : ScalarParameter) :
    EntryParameters.readValue (memory p initial).entryParameters (scalarParameterAddress p slot)
      (.unsigned slot.width)=some (scalarParameterValue p slot,scalarParameterPayload p slot):=by
  have shape : EntryParameters.storageShape (.unsigned slot.width)=
      some ⟨(scalarParameterPayload p slot).size,(scalarParameterPayload p slot).positive⟩:=by
    cases slot <;> rfl
  have decoded : EntryParameters.decodePayload (.unsigned slot.width) (scalarParameterPayload p slot)=
      some (scalarParameterValue p slot):=EntryParameters.decodePayload_unsigned slot.width (scalarParameterBits p slot)
  unfold EntryParameters.readValue
  rw [shape]
  dsimp only [bind,Option.bind]
  rw [scalar_parameter_bytes p initial a b pre slot]
  dsimp only [bind,Option.bind]
  rw [decoded]
  rfl

/-- C/T loads use their actual initialized argument bytes for every Oracle;
this supplies the fixed output pointer and loop bound needed by the kernel. -/
theorem scalar_parameter_source (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (query : Nat) (slot : ScalarParameter) :
    MachineState.readLoadValue (memory p initial) ((geometry p).threadId thread) oracle query .param
      (BitVec.ofNat 64 slot.offset) (.unsigned slot.width)=.ok (scalarParameterValue p slot):=by
  have resolved : (memory p initial).addressing.resolve ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 slot.offset)=some (scalarParameterAddress p slot):=by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      geometry,LaunchGeometry.threadId,scalarParameterAddress]
  simp only [MachineState.readLoadValue,↓reduceIte,resolved,bind,Except.bind,pure,Except.pure]
  change (match EntryParameters.readValue (memory p initial).entryParameters
      (scalarParameterAddress p slot) (.unsigned slot.width) with
      | some (value,_)=>Except.ok value
      | none=>Except.error (MachineFault.memory "missing or malformed kernel launch parameter"))=_
  rw [scalar_parameter_value p initial a b pre slot]

def scalarParameterAccess (p : Params) (slot : ScalarParameter) : MemoryAccess SymbolicByte:=
  ⟨⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 slot.offset,
      (scalarParameterPayload p slot).size,(scalarParameterPayload p slot).positive,
      by cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]⟩,(scalarParameterPayload p slot).bytes⟩

theorem scalar_parameter_access (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (slot : ScalarParameter) :
    MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 slot.offset) (scalarParameterPayload p slot) (scalarParameterPayload p slot).size=
      .ok (scalarParameterAccess p slot):=by
  apply MachineState.makeMemoryAccess_of_valid (hinput:=by rfl)
    (memory p initial) ((geometry p).threadId thread) .param (BitVec.ofNat 64 slot.offset)
    (scalarParameterPayload p slot) (scalarParameterPayload p slot).size
    (scalarParameterAddress p slot)
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      scalarParameterAddress,geometry,LaunchGeometry.threadId]
  · cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]
  · cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]
  · cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]
  · intro i
    cases slot <;>
      simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
        AddressWidths.forSpace,geometry,LaunchGeometry.threadId,scalarParameterAddress,
        ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,
        encodeInteger,IntegerWidth.bytes,Footprint.byteAt,BitVec.ofNat_add]
  · intro i
    have cap:=pre.parameterCapacity
    have bound:=i.isLt
    have within : slot.offset+i.val<p.parameterWindow.size:=by
      cases slot <;>
        simp only [scalarParameterPayload,ScalarParameter.width,scalarParameterBits,
          encodeInteger,IntegerWidth.bytes,IntegerWidth.bits] at bound
      all_goals
        simp only [ScalarParameter.offset]
        omega
    have small : slot.offset+i.val<2^64:=by
      have noWrap:=p.parameterWindow.noWrap
      omega
    have baseSmall : slot.offset<2^64:=by cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]
    have baseNat : (BitVec.ofNat 64 slot.offset).toNat=slot.offset:=Nat.mod_eq_of_lt baseSmall
    have reduced : (slot.offset+i.val)%18446744073709551616=slot.offset+i.val:=Nat.mod_eq_of_lt small
    simp [memory,scalarParameterAddress,Footprint.byteAt,baseNat,reduced,within]

def scalarParameterResult (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (slot : ScalarParameter) : MachineState:=
  ((state.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (scalarParameterAccess p slot),none⟩).advance).write slot.register (scalarParameterValue p slot)

@[simp] theorem scalar_parameter_integer16_type (slot : ScalarParameter) :
    MachineState.integer16Type (.unsigned slot.width)=false := by
  cases slot <;> rfl

/-- Actual C/T source instructions succeed without consuming a data Oracle
answer. The real parameter read events are retained in the returned state. -/
theorem actual_scalar_parameter_load (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (state : MachineState) (oracle : Oracle) (slot : ScalarParameter) :
    state.evalLoad (geometry p) thread (memory p initial) oracle (scalarParameterLoad slot)=
      .ok (scalarParameterResult p thread state slot):=by
  have pointer : state.memoryPointer (geometry p) thread (scalarParameterLoad slot).address=
      .ok (BitVec.ofNat 64 slot.offset):=by
    simp [MachineState.memoryPointer,scalarParameterLoad,MachineState.operand,
      MachineState.pointerBits,pure,bind,Except.bind,Except.pure]
  have encoding : encodeMemoryValue (.unsigned slot.width) (scalarParameterValue p slot)=
      some (scalarParameterPayload p slot):=by cases slot <;> rfl
  have size : (scalarParameterPayload p slot).size≤8:=by cases slot <;> norm_num [scalarParameterAddress,ScalarParameter.offset,scalarParameterPayload,ScalarParameter.width,scalarParameterBits,encodeInteger,IntegerWidth.bytes,IntegerWidth.bits]
  have access:=scalar_parameter_access p initial a b pre thread slot
  simp only [MachineState.evalLoad,pointer,bind,Except.bind]
  simp [scalarParameterLoad,scalar_parameter_source p initial a b pre thread oracle state.query slot,
    encoding,Nat.not_lt.mpr size,access,MachineState.loadNextQuery,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,scalarParameterResult,
    pure,bind,Except.bind,Except.pure]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ (scalar_parameter_integer16_type slot)


#print axioms source_scalar_parameter_fetch
#print axioms scalar_parameter_source
#print axioms actual_scalar_parameter_load
end HopperMatmulParam
