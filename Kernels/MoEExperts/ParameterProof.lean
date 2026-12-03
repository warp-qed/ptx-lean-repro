import Kernels.MoEExperts.MemoryGraphProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
abbrev ParameterSlot := Fin 9
def slotOffset (slot : ParameterSlot) : Nat := if slot.val<6 then 8*slot.val else 48+4*(slot.val-6)
def slotSize (slot : ParameterSlot) : Nat := if slot.val<6 then 8 else 4
def slotType (slot : ParameterSlot) : ScalarType :=
  if slot.val<6 then .unsigned .w64 else .unsigned .w32
-- Canonical IDs include every preceding declaration class, including predicates.
def slotDst (slot : ParameterSlot) : Nat :=
  if slot.val<6 then 39+slot.val else 5+(slot.val-6)
def parameterLoad (slot : ParameterSlot) : ScalarLoad :=
  ⟨slotType slot,.param,⟨.weak,none,.generic⟩,slotDst slot,
    ⟨.immediate (.bits 64 (BitVec.ofNat 64 (slotOffset slot))),0⟩⟩
def parameterAccess (p : Params) (slot : ParameterSlot) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot),
      encoded.size,encoded.positive,by rw [hsize];fin_cases slot <;> decide⟩,encoded.bytes⟩
def parameterResult (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) : MachineState :=
  ({(s.emitMemory (geometry p) thread
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,
      some (parameterAccess p slot encoded hsize),none⟩).advance with query:=s.query+1}).write
    (slotDst slot) value
structure ParameterAnswer (slot : ParameterSlot) where
  value : Scalar
  encoded : EncodedScalar
  size : encoded.size=slotSize slot
  typed : (slotType slot).accepts value
  encoding : encodeMemoryValue (slotType slot) value=some encoded
def parameterPrefix (p : Params) (thread : ThreadCoord (geometry p))
    (answers : ∀ slot,ParameterAnswer slot) : Nat → MachineState
  | 0=>MachineState.initial (geometry p) thread
  | n+1=>
    let previous:=parameterPrefix p thread answers n
    if h : n<9 then
      let slot : ParameterSlot:=⟨n,h⟩
      let answer:=answers slot
      parameterResult p thread previous slot answer.value answer.encoded answer.size
    else previous
noncomputable abbrev runState (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat) :=
  MachineState.run program (geometry p) thread profile (memory p) O steps

theorem parameter_byte_resolves (p : Params) (slot : ParameterSlot)
    (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (i : Fin encoded.size) :
    (memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)=
      some ⟨3,slotOffset slot+i.val⟩ := by
  have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
  have ho : slotOffset slot+i.val<64 := by fin_cases slot <;> simp [slotSize,slotOffset] at * <;> omega
  have hm : (slotOffset slot+i.val)%18446744073709551616=slotOffset slot+i.val :=
    Nat.mod_eq_of_lt (by omega)
  have hoff : (BitVec.ofNat 64 (slotOffset slot)).toNat=slotOffset slot := by fin_cases slot <;> decide
  simp [memory,parameterAccess,Footprint.byteAt,BitVec.add_def,hoff,BitVec.toNat_ofNat,hm,ho]

theorem truncate64 (value : BitVec 64) : AddressWidth.b64.truncate value=value := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt value.isLt,BitVec.ofNat_toNat]

theorem parameter_access_valid (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size=
      .ok (parameterAccess p slot encoded hsize) := by
  apply MachineState.makeMemoryAccess_of_valid (memory p) ((geometry p).threadId thread) .param
    (BitVec.ofNat 64 (slotOffset slot)) encoded encoded.size
    ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot)⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,geometry,LaunchGeometry.threadId]
  · exact encoded.positive
  · rw [hsize];fin_cases slot <;> decide
  · change (BitVec.ofNat 64 (slotOffset slot)).toNat%encoded.size=0
    rw [hsize];fin_cases slot <;> decide
  · intro i
    have hm : ((slotOffset slot)+i.val)%18446744073709551616=(slotOffset slot)+i.val := by
      apply Nat.mod_eq_of_lt
      have hi : i.val<slotSize slot := by simpa only [←hsize] using i.isLt
      fin_cases slot <;> simp [slotOffset,slotSize] at * <;> omega
    have hi64 : i.val%18446744073709551616=i.val := Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,
      BitVec.add_def,hm,hi64]
  · intro i
    change ((memory p).layout ((parameterAccess p slot encoded hsize).footprint.byteAt i)).isSome=true
    rw [parameter_byte_resolves p slot encoded hsize i];rfl

theorem actual_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (hsize : encoded.size=slotSize slot) (htype : (slotType slot).accepts value)
    (he : encodeMemoryValue (slotType slot) value=some encoded)
    (O : Oracle) (ho : O s.query=.scalar value) :
    s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=
      .ok (parameterResult p thread s slot value encoded hsize) := by
  have ha := parameter_access_valid p thread slot encoded hsize
  have hwide : encoded.size≤8 := by rw [hsize];fin_cases slot <;> decide
  have hpointer : s.memoryPointer (geometry p) thread (parameterLoad slot).address=
      .ok (BitVec.ofNat 64 (slotOffset slot)) := by
    change Except.ok ((BitVec.ofNat 64 (slotOffset slot)).setWidth 64+0)=_
    simp
  simp only [MachineState.evalLoad]
  rw [hpointer]
  simp [parameterLoad,MachineState.readOracle,MachineState.requireType,
    he,hwide,ha,htype,ho,ordinaryMemorySemanticsIn,MemoryOperation.wellFormed,
    MemoryAttributes.wellFormed,parameterResult,pure,bind,Except.bind,Except.pure,Except.mapError]

theorem parameter_encoding_size (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (ht : (slotType slot).accepts value) (he : encodeMemoryValue (slotType slot) value=some encoded) :
    encoded.size=slotSize slot := by
  exact encoded_size_of_memoryBytes (slotType slot) value encoded he (slotSize slot)
    (by fin_cases slot <;> rfl)

theorem successful_parameter_load (p : Params) (thread : ThreadCoord (geometry p))
    (s next : MachineState) (slot : ParameterSlot) (O : Oracle)
    (h : s.evalLoad (geometry p) thread (memory p) O (parameterLoad slot)=.ok next) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      O s.query=.scalar value ∧ (slotType slot).accepts value ∧
      encodeMemoryValue (slotType slot) value=some encoded ∧
      next=parameterResult p thread s slot value encoded hsize := by
  obtain ⟨raw,value,encoded,access,hraw,ho,ht,he,rest⟩ :=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory p) O (parameterLoad slot) h
  have hs := parameter_encoding_size slot value encoded ht he
  exact ⟨value,encoded,hs,ho,ht,he,
    Except.ok.inj (h.symm.trans (actual_parameter_load p thread s slot value encoded hs ht he O ho))⟩

theorem source_parameter_fetch (slot : ParameterSlot) :
    program[slot.val]?=some ⟨none,.load (parameterLoad slot)⟩ := by
  fin_cases slot <;> rfl

theorem complete_parameter_prefix (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runState p profile thread O steps).status=.exited)
    (count : Nat) (hc : count≤9) :
    (runState p profile thread O count).pc=count ∧
    (runState p profile thread O count).status=.running ∧
    (runState p profile thread O count).query=count ∧
    (runState p profile thread O count).instruction=count+1 ∧
    ∀ slot : ParameterSlot,slot.val<count →
      ∃ next,
        (runState p profile thread O slot.val).evalLoad (geometry p) thread (memory p)
          O (parameterLoad slot)=.ok next ∧
        runState p profile thread O (slot.val+1)=next := by
  induction count with
  | zero =>
    refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro slot h;omega
  | succ count ih =>
    obtain ⟨hpc,hrunning,hquery,hinstruction,hprefix⟩ := ih (by omega)
    let slot : ParameterSlot:=⟨count,by omega⟩
    have hbefore := MachineState.running_index_before_exit program (geometry p) thread profile
      (memory p) O steps count hexit hrunning
    obtain ⟨next,heval,hnext⟩ :=
      MachineState.run_unconditional_load_success_of_exit program (geometry p) thread profile
        (memory p) O steps count (parameterLoad slot) hexit hbefore hrunning
        (by rw [hpc];exact source_parameter_fetch slot)
    change runState p profile thread O (count+1)=next at hnext
    obtain ⟨value,ho,hpcnext,hinext,hqnext,hsnext,hreg,hframe⟩ :=
      MachineState.evalLoad_state_frame (runState p profile thread O count) next
        (geometry p) thread (memory p) O (parameterLoad slot) heval
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [hnext,hpcnext,hpc]
    · rw [hnext,hsnext,hrunning]
    · rw [hnext,hqnext,hquery]
    · rw [hnext,hinext,hinstruction]
    · intro earlier hlt
      by_cases hearlier : earlier.val<count
      · exact hprefix earlier hearlier
      · have heq : earlier=slot := Fin.ext (by dsimp [slot];omega)
        subst earlier
        exact ⟨next,heval,hnext⟩


#print axioms parameter_byte_resolves
#print axioms truncate64
#print axioms parameter_access_valid
#print axioms actual_parameter_load
#print axioms parameter_encoding_size
#print axioms successful_parameter_load
#print axioms source_parameter_fetch
#print axioms complete_parameter_prefix
end MoEExperts
