import Common.PTX

/- Local TMA interpreter witnesses with finite descriptor/shared allocations.
These are not full Consistent witnesses, parsed kernels or application migrations. -/
namespace PTX.Tests.TmaDataExecution
open PTX.Model

def geometry : LaunchGeometry := ⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩
def coord : ThreadCoord geometry :=
  ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩,
   ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
def thread : ThreadId := geometry.threadId coord
def state : MachineState := MachineState.initial geometry coord
def tile : TensorMap2D := ⟨.u64,0,2,1,16,2,1,1,.none⟩
def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b64,.b64,.b64⟩,[]⟩,fun a =>
    match a.space with
    | .global 0 => if 256 ≤ a.offset.toNat ∧ a.offset.toNat < 384 then some ⟨0,a.offset.toNat-256⟩ else none
    | .shared owner => if owner = thread.cta ∧ a.offset.toNat < 64 then some ⟨1,a.offset.toNat⟩ else none
    | _ => none⟩

def zero0 : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,0,8,by decide,by decide⟩,fun _ => .bits 0⟩
def zero8 : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,8,8,by decide,by decide⟩,fun _ => .bits 0⟩
def barrierAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared thread.cta,32,8,by decide,by decide⟩,fun _ => .bits 0⟩
def descriptorAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,256,128,by decide,by decide⟩,fun i => .tensorMapFragment tile i⟩

theorem zero0_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 0
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero0 := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 0 _ 8 ⟨.shared thread.cta,0⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem zero8_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 8
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok zero8 := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 8 _ 8 ⟨.shared thread.cta,8⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem barrier_access_valid :
    MachineState.makeMemoryAccess memory thread .sharedCTA 32
      ⟨8,by decide,fun _ => .bits 0⟩ 8 = .ok barrierAccess := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .sharedCTA 32 _ 8 ⟨.shared thread.cta,32⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

theorem descriptor_access_valid :
    MachineState.makeMemoryAccess memory thread .generic 256
      ⟨128,by decide,fun i => .tensorMapFragment tile i⟩ 64 = .ok descriptorAccess := by
  apply MachineState.makeMemoryAccess_of_valid memory thread .generic 256 _ 64 ⟨.global 0,256⟩
  all_goals first | decide | (unfold AddressModel.footprintMatches; decide)

def spec : Tma2DInstruction :=
  ⟨⟨.immediate (.bits 64 256),0⟩,.immediate (.bits 32 (BitVec.ofInt 32 (-2))),
    .immediate (.bits 32 0),⟨.immediate (.bits 64 0),0⟩,.sharedCTA,
    ⟨.immediate (.bits 64 32),0⟩,.sharedCTA,none⟩
def oracle : Oracle := fun q => if q = 0 then .tensorMap2D tile else .scalar (.bits 32 99)

theorem host_properties_valid : tile.valid := by decide

theorem zero_fill_elements_can_execute :
    ∃ events, state.tma2DElements geometry coord memory oracle spec tile (-2) 0 0 =
      .ok (1,events) := by
  have h0 := zero0_valid
  have h8 := zero8_valid
  dsimp [thread] at h0 h8
  refine ⟨?_,?_⟩
  swap
  simp [MachineState.tma2DElements,MachineState.tmaElementStep,List.foldlM_cons,List.foldlM_nil,List.range_succ,
    tile,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,TensorMap2D.sourceByte,
    TensorMap2D.sharedByte,swizzle16,Swizzle16Mode.sourceMask,spec,state,MachineState.initial,h0,h8,
    pure,bind,Except.bind,Except.pure]
  rfl


theorem zero_fill_instruction_can_execute :
    ∃ next, state.evalTma2D geometry coord memory oracle spec = .ok next ∧
      next.query = 1 ∧ next.events.length = 7 := by
  obtain ⟨events,he⟩ := zero_fill_elements_can_execute
  have hlen : events.length = 2 := by
    have ha := MachineState.tma2DElements_accounting state geometry coord memory oracle spec
      tile (-2) 0 0 1 events he
    have hc : MachineState.tmaReadCount tile (-2) 0 (List.range tile.elements) = 0 := by decide
    rw [hc] at ha
    simpa [tile,TensorMap2D.elements,TensorMap2D.rows] using ha.2
  have hn := he
  dsimp [state,MachineState.initial,spec,tile] at hn
  have hb := barrier_access_valid
  have hd := descriptor_access_valid
  dsimp [thread,tile] at hb hd
  refine ⟨?_,?_,?_,?_⟩
  rotate_left 1
  · simp [MachineState.evalTma2D,MachineState.readTensorMap2D,oracle,state,
      MachineState.initial,spec,tile,TensorElementType.transportSupported,TensorElementType.bytes,
      TensorMap2D.valid,
      MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,MachineState.bits,
      MachineState.mbarrierAddress,MachineState.tensorMapRead,
      MBarrierInstruction.targetOwnerValid,barrierAccess,descriptorAccess,hb,hd,hn,
      pure,bind,Except.bind,Except.pure]
    rfl
  · rfl
  · simp [MachineState.advance,tma2DEvents_length,hlen]


end PTX.Tests.TmaDataExecution
