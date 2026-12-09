
import Common.Proof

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
def memory : MemoryEnvironment := ⟨addressModel,layout,fun _ => none⟩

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
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread space _ _ 16 address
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
    ∃ events, state.bulkCopyChunks geometry coord memory oracle outgoing 0 64 1 = .ok (1,events) := by
  obtain ⟨read,hread,hreadspace⟩ :=
    valid_access .sharedCTA 0 (payload 0) (Or.inr rfl) (by decide) (by decide)
  obtain ⟨write,hwrite,hwritespace⟩ :=
    valid_access .global 64 (payload 0) (Or.inl rfl) (by decide) (by decide)
  dsimp [thread,AddressModel.directTarget] at hread hwrite hreadspace hwritespace
  have inputBytes : MachineState.readMemoryBytes memory (geometry.threadId coord) oracle
      0 .sharedCTA (BitVec.ofNat 64 0) 16 (by decide)=.ok (⟨16,by decide,payload 0⟩,1):=rfl
  have writable : MachineState.checkEntryParameterWrite memory (geometry.threadId coord)
      write.footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl,hwritespace]
    all_goals rfl
  have plan : state.bulkCopyQueryPlan geometry coord memory outgoing 0 1=(1,[(0,0)]):=rfl
  refine ⟨?_,?_⟩
  swap
  rw [MachineState.bulkCopyChunks,plan]
  simp [MachineState.bulkCopyChunk,List.mapM_cons,List.mapM_nil,
    MachineState.readOracleBytes,oracle,state,MachineState.initial,outgoing,
    BulkCopyRoute.source,BulkCopyRoute.destination,inputBytes,writable,hread,hwrite,hreadspace,hwritespace,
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
    all_goals rfl
  · rfl
  · have hc := MachineState.bulkCopyChunks_effect_count
      state geometry coord memory oracle outgoing 0 64 1 1 events hevents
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



def incoming : BulkCopyInstruction :=
  ⟨.globalToCTA,.weak,⟨.immediate (.bits 64 0),0⟩,
    ⟨.immediate (.bits 64 64),0⟩,.immediate (.bits 32 16),
    some (.sharedCTA,⟨.immediate (.bits 64 32),0⟩),none⟩
def incomingOracle (bytes : Fin 16 → SymbolicByte) : Oracle :=
  fun _ => .bytes 16 bytes
def incomingBarrierAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,32,8,by decide,by decide⟩,fun _ => .bits 0⟩

theorem incoming_barrier_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 32
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok incomingBarrierAccess := by
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) memory thread .sharedCTA 32 _ 8 ⟨.shared thread.cta,32⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem incoming_chunks_can_execute (bytes : Fin 16 → SymbolicByte) :
    ∃ events, state.bulkCopyChunks geometry coord memory (incomingOracle bytes) incoming 0 64 1 =
      .ok (1,events) := by
  obtain ⟨read,hread,hreadspace⟩ :=
    valid_access .global 0 bytes (Or.inl rfl) (by decide) (by decide)
  obtain ⟨write,hwrite,hwritespace⟩ :=
    valid_access .sharedCTA 64 bytes (Or.inr rfl) (by decide) (by decide)
  dsimp [thread,AddressModel.directTarget] at hread hwrite hreadspace hwritespace
  have inputBytes : MachineState.readMemoryBytes memory (geometry.threadId coord) (incomingOracle bytes)
      0 .global (BitVec.ofNat 64 0) 16 (by decide)=.ok (⟨16,by decide,bytes⟩,1):=rfl
  have writable : MachineState.checkEntryParameterWrite memory (geometry.threadId coord)
      write.footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl,hwritespace]
    all_goals rfl
  have plan : state.bulkCopyQueryPlan geometry coord memory incoming 0 1=(1,[(0,0)]):=rfl
  refine ⟨?_,?_⟩
  swap
  rw [MachineState.bulkCopyChunks,plan]
  simp [MachineState.bulkCopyChunk,List.mapM_cons,List.mapM_nil,
    MachineState.readOracleBytes,incomingOracle,state,MachineState.initial,incoming,
    BulkCopyRoute.source,BulkCopyRoute.destination,inputBytes,writable,hread,hwrite,hreadspace,hwritespace,
    pure,bind,Except.bind,Except.pure]
  all_goals rfl

theorem incoming_instruction_can_execute (bytes : Fin 16 → SymbolicByte) :
    ∃ next, state.evalBulkCopy geometry coord memory (incomingOracle bytes) incoming = .ok next ∧
      next.query = 1 ∧ next.events.length = 5 := by
  obtain ⟨events,hevents⟩ := incoming_chunks_can_execute bytes
  have hn := hevents
  dsimp [state,incoming,MachineState.initial] at hn
  have hb := incoming_barrier_access_valid
  dsimp [thread] at hb
  refine ⟨?_,?_,?_,?_⟩
  rotate_left 1
  · simp [MachineState.evalBulkCopy,incoming,state,MachineState.initial,
      MachineState.uint32Operand,MachineState.operand,MachineState.bits,
      MachineState.memoryPointer,MachineState.pointerBits,hn,
      MachineState.mbarrierAddress,MBarrierInstruction.targetOwnerValid,
      incomingBarrierAccess,hb,pure,bind,Except.bind,Except.pure]
    all_goals rfl
  · rfl
  · have hc := MachineState.bulkCopyChunks_effect_count
      state geometry coord memory (incomingOracle bytes) incoming 0 64 1 1 events hevents
    simp [MachineState.advance,hc]

theorem incoming_requires_barrier (bytes : Fin 16 → SymbolicByte) :
    state.evalBulkCopy geometry coord memory (incomingOracle bytes)
      {incoming with barrier := none} =
        .error (.memory "incoming bulk copy requires an mbarrier operand") := by
  obtain ⟨events,hevents⟩ := incoming_chunks_can_execute bytes
  have hn := hevents
  change state.bulkCopyChunks geometry coord memory (incomingOracle bytes)
    {incoming with barrier := none} 0 64 1 = .ok (1,events) at hn
  dsimp [state,incoming,MachineState.initial] at hn
  simp [MachineState.evalBulkCopy,incoming,state,MachineState.initial,
    MachineState.uint32Operand,MachineState.operand,MachineState.bits,
    MachineState.memoryPointer,MachineState.pointerBits,hn,pure,bind,Except.bind,Except.pure]
  rfl

theorem incoming_wrong_size_rejected :
    state.evalBulkCopy geometry coord memory (fun _ => .bytes 8 (fun _ => .bits 99)) incoming =
      .error .oracleType := rfl


theorem incoming_chunk_can_execute (bytes : Fin 16 → SymbolicByte) :
    ∃ events, state.bulkCopyChunk geometry coord memory (incomingOracle bytes) incoming 0 64 0 =
      .ok events := by
  obtain ⟨read,hread,hreadspace⟩ :=
    valid_access .global 0 bytes (Or.inl rfl) (by decide) (by decide)
  obtain ⟨write,hwrite,hwritespace⟩ :=
    valid_access .sharedCTA 64 bytes (Or.inr rfl) (by decide) (by decide)
  dsimp [thread,AddressModel.directTarget] at hread hwrite hreadspace hwritespace
  have inputBytes : MachineState.readMemoryBytes memory (geometry.threadId coord) (incomingOracle bytes)
      0 .global (BitVec.ofNat 64 0) 16 (by decide)=.ok (⟨16,by decide,bytes⟩,1):=rfl
  have writable : MachineState.checkEntryParameterWrite memory (geometry.threadId coord)
      write.footprint=.ok ():=by
    rw [MachineState.checkEntryParameterWrite_no_windows _ _ _ rfl,hwritespace]
    all_goals rfl
  refine ⟨?_,?_⟩
  swap
  simp [MachineState.bulkCopyChunk,
    MachineState.readOracleBytes,incomingOracle,state,MachineState.initial,incoming,
    BulkCopyRoute.source,BulkCopyRoute.destination,inputBytes,writable,hread,hwrite,hreadspace,hwritespace,
    pure,bind,Except.bind,Except.pure]
  all_goals rfl

theorem incoming_actual_data_inventory (bytes : Fin 16 → SymbolicByte) :
    ∃ (read write : MemoryAccess SymbolicByte) (events : List (Event SymbolicByte)),
      state.bulkCopyChunk geometry coord memory (incomingOracle bytes) incoming 0 64 0 = .ok events ∧
      HEq read.payload bytes ∧ HEq write.payload bytes ∧
      MachineState.makeMemoryAccess memory thread .global 0 ⟨16,by decide,bytes⟩ 16 = .ok read ∧
      MachineState.makeMemoryAccess memory thread .sharedCTA 64 ⟨16,by decide,bytes⟩ 16 = .ok write ∧
      events =
        [⟨.asynchronous thread 1 0 0,
          .memory ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some read,none⟩⟩,
         ⟨.asynchronous thread 1 0 1,
          .memory ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some write⟩⟩] := by
  obtain ⟨events,he⟩ := incoming_chunk_can_execute bytes
  obtain ⟨p,read,write,nextQuery,hbytes,hr,hw,hevents⟩ :=
    MachineState.bulkCopyChunk_event_provenance state geometry coord memory
      (incomingOracle bytes) incoming 0 64 0 0 events he
  change Except.ok (⟨16,by decide,bytes⟩,1) = .ok (p,nextQuery) at hbytes
  obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Except.ok.inj hbytes)
  obtain ⟨_,_,_,_,_,hrBytes,_⟩ := MachineState.makeMemoryAccess_sound memory thread .global 0
    ⟨16,by decide,bytes⟩ 16 read hr
  obtain ⟨_,_,_,_,_,hwBytes,_⟩ := MachineState.makeMemoryAccess_sound memory thread .sharedCTA 64
    ⟨16,by decide,bytes⟩ 16 write hw
  exact ⟨read,write,events,he,hrBytes,hwBytes,hr,hw,hevents⟩

/- Only local evaluator/completion ownership is tested here. False rf/co
means this graph is not asserted Consistent, nor is a wait/lifetime assumed. -/
noncomputable def incomingLocalGraph (next : MachineState) : ExecutionGraph SymbolicByte :=
  ⟨next.events,memory.layout,(fun _ => .bits 0),(fun _ _ _ => False),
    (fun _ _ _ => False),(fun _ _ => False),none⟩

theorem incoming_actual_completion_provenance (bytes : Fin 16 → SymbolicByte) :
    ∃ next, state.evalBulkCopy geometry coord memory (incomingOracle bytes) incoming = .ok next ∧
      (incomingLocalGraph next).bulkCompleteTxOf 1 4 := by
  obtain ⟨next,he,hq,hlen⟩ := incoming_instruction_can_execute bytes
  obtain ⟨size,hsize,hcomplete⟩ := ExecutionGraph.evalBulkCopy_incoming_completeTxOf_in_context
    (incomingLocalGraph next) state next geometry coord memory (incomingOracle bytes) incoming [] []
    (by decide) he (by simp [incomingLocalGraph])
  have hs : size = 16 := by
    change Except.ok 16 = .ok size at hsize
    exact (Except.ok.inj hsize).symm
  subst size
  exact ⟨next,he,hcomplete⟩

#print axioms incoming_actual_data_inventory
#print axioms incoming_actual_completion_provenance

end PTX.Tests.BulkExecution
