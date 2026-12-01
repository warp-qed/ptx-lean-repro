
import Common.PTX

/- Local interpreter witnesses with finite allocations; not full Consistent,
parsed-source kernel proofs, or application migrations. -/
namespace PTX.Tests.BulkExecution
open PTX.Model

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def thread : ThreadId := geometry.threadId coord

def addressModel : AddressModel :=
  ⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩
def layout (a : ByteAddress) : Option PhysicalByte :=
  if a.offset.toNat < 128 then
    match a.space with
    | .global 0 => some ⟨0,a.offset.toNat⟩
    | .shared owner => if owner = thread.cta then some ⟨1,a.offset.toNat⟩ else none
    | _ => none
  else none
def memory : MemoryEnvironment := ⟨addressModel,layout⟩

theorem truncate64 (x : BitVec 64) : AddressWidth.b64.truncate x = x := by
  simp [AddressWidth.truncate,AddressWidth.bits,Nat.mod_eq_of_lt x.isLt,BitVec.ofNat_toNat]

theorem valid_access (space : AddressSpace) (base : Nat)
    (payload : Fin 16 → SymbolicByte)
    (hspace : space = .global ∨ space = .sharedCTA)
    (hbase : base+16 ≤ 128) (halign : base%16 = 0) :
    ∃ access, MachineState.makeMemoryAccess memory thread space (BitVec.ofNat 64 base)
      ⟨16,by decide,payload⟩ 16 = .ok access ∧
      access.footprint.space = (AddressModel.directTarget thread space (BitVec.ofNat 64 base)).space := by
  classical
  have hbase64 : base < 2^64 := by omega
  have hbound : (BitVec.ofNat 64 base).toNat+16 ≤ 2^64 := by
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hbase64]
    omega
  let address := AddressModel.directTarget thread space (BitVec.ofNat 64 base)
  let fp : Footprint := ⟨address.space,address.offset,16,by decide,hbound⟩
  refine ⟨⟨fp,payload⟩,?_,rfl⟩
  apply MachineState.makeMemoryAccess_of_valid memory thread space _ _ 16 address
  · rcases hspace with rfl | rfl <;>
      simp [memory,addressModel,AddressModel.resolve,AddressWidths.forSpace,truncate64,address]
  · decide
  · simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hbase64] using halign
  · simpa only [address,AddressModel.directTarget,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hbase64]
      using halign
  · intro i
    have hi16 : i.val < 16 := i.isLt
    rcases hspace with rfl | rfl <;>
      simp [memory,addressModel,AddressModel.resolve,
        AddressWidths.forSpace,truncate64,address,AddressModel.directTarget,Footprint.byteAt,BitVec.add_def,BitVec.toNat_ofNat]
    all_goals (congr 1; omega)
  · intro i
    have hi16 : i.val < 16 := i.isLt
    rcases hspace with rfl | rfl <;>
      simp [memory,layout,address,AddressModel.directTarget,Footprint.byteAt,
        BitVec.toNat_ofNat,
        thread,geometry,coord,LaunchGeometry.threadId]
    all_goals omega


def state : MachineState := MachineState.initial geometry coord
def payload (query : Nat) : Fin 16 → SymbolicByte :=
  fun i => .bits (BitVec.ofNat 8 (16*query+i.val))
def oracle : Oracle := fun q => .bytes 16 (payload q)
def outgoing : BulkCopyInstruction :=
  ⟨.ctaToGlobal,.weak,⟨.immediate (.bits 64 0),0⟩,
    ⟨.immediate (.bits 64 64),0⟩,.immediate (.bits 32 16),none,none⟩

theorem outgoing_chunk_can_execute :
    ∃ events, state.bulkCopyChunks geometry coord memory oracle outgoing 0 64 1 = .ok events := by
  obtain ⟨read,hread,hreadspace⟩ :=
    valid_access .sharedCTA 0 (payload 0) (Or.inr rfl) (by decide) (by decide)
  obtain ⟨write,hwrite,hwritespace⟩ :=
    valid_access .global 64 (payload 0) (Or.inl rfl) (by decide) (by decide)
  dsimp [thread,AddressModel.directTarget] at hread hwrite hreadspace hwritespace
  refine ⟨?_,?_⟩
  swap
  simp [MachineState.bulkCopyChunks,MachineState.bulkCopyChunk,List.mapM_cons,List.mapM_nil,
    MachineState.readOracleBytes,oracle,state,MachineState.initial,outgoing,
    BulkCopyRoute.source,BulkCopyRoute.destination,hread,hwrite,hreadspace,hwritespace,
    pure,bind,Except.bind,Except.pure]
  all_goals rfl

theorem outgoing_instruction_can_execute :
    ∃ next, state.evalBulkCopy geometry coord memory oracle outgoing = .ok next ∧
      next.query = 1 ∧ next.events.length = 4 := by
  obtain ⟨events,hevents⟩ := outgoing_chunk_can_execute
  have hn := hevents
  dsimp [state,outgoing,MachineState.initial] at hn
  refine ⟨?_,?_,?_,?_⟩
  rotate_left 1
  · simp [MachineState.evalBulkCopy,outgoing,state,MachineState.initial,
      MachineState.uint32Operand,MachineState.operand,MachineState.bits,
      MachineState.memoryPointer,MachineState.pointerBits,hn,
      pure,bind,Except.bind,Except.pure]
    rfl
  · rfl
  · have hc := MachineState.bulkCopyChunks_effect_count
      state geometry coord memory oracle outgoing 0 64 1 events hevents
    simp [MachineState.advance,hc]


theorem wrong_payload_size_rejected :
    state.evalBulkCopy geometry coord memory
      (fun _ => .bytes 8 (fun _ => .bits 0)) outgoing = .error .oracleType := rfl

theorem nonmultiple_of_sixteen_size_rejected :
    state.evalBulkCopy geometry coord memory oracle
      {outgoing with size := .immediate (.bits 32 15)} =
        .error (.memory "bulk copy size must be a multiple of 16 bytes") := rfl

theorem misaligned_destination_rejected :
    state.evalBulkCopy geometry coord memory oracle
      {outgoing with destination := ⟨.immediate (.bits 64 65),0⟩} =
        .error (.memory "bulk copy source and destination require 16-byte alignment") := rfl

theorem zero_size_is_oracle_independent (left right : Oracle) :
    state.evalBulkCopy geometry coord memory left
      {outgoing with size := .immediate (.bits 32 0)} =
    state.evalBulkCopy geometry coord memory right
      {outgoing with size := .immediate (.bits 32 0)} := rfl

end PTX.Tests.BulkExecution
