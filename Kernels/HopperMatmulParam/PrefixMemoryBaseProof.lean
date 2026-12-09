import Kernels.HopperMatmulParam.TmaSourceBoundsProof
import Kernels.HopperMatmulParam.DescriptorAccessLayoutProof
import Kernels.HopperMatmulParam.SharedWriteBaseProof
import Common.Proof.Execution.Collectives.WgmmaAccessShapeRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Proof-side classification of actual prefix facets: aligned shared f16,
or an input allocation that cannot be output C or shared storage. -/
def PrefixAccess (p : Params) (initial : InitialMemory) (access : MemoryAccess SymbolicByte) : Prop:=
  ((∃ owner,access.footprint.space=.shared owner) ∧
    access.footprint.size=2 ∧ access.footprint.base.toNat%2=0) ∨
  (∀ byte value,access.atPhysical (memory p initial).layout byte value →
    byte.allocation≠2 ∧ byte.allocation≠6)

def StatePrefixMemory (p : Params) (initial : InitialMemory) (state : MachineState) : Prop:=
  ∀ event operation,event∈state.events → event.memory?=some operation →
    operation.wellFormed ∧ ∀ access,(operation.read=some access ∨ operation.write=some access) →
      PrefixAccess p initial access

theorem prefix_memory_of_events_equal (p : Params) (initial : InitialMemory)
    (first last : MachineState) (equal : last.events=first.events)
    (property : StatePrefixMemory p initial first) : StatePrefixMemory p initial last:=by
  simpa only [StatePrefixMemory,equal] using property

theorem made_shared_prefix_access (p : Params) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (raw : BitVec 64) (payload : EncodedScalar)
    (access : MemoryAccess SymbolicByte) (two : payload.size=2)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread)
      .sharedCTA raw payload payload.size=.ok access) : PrefixAccess p initial access:=by
  obtain ⟨address,resolved,spaceEq,baseEq,sizeEq,payloadEq,positive,rawAligned,aligned,rest⟩:=
    MachineState.makeMemoryAccess_sound (memory p initial) ((geometry p).threadId thread)
      .sharedCTA raw payload payload.size access made
  have projected:=congrArg (Option.map ByteAddress.space) resolved
  change some (MemorySpace.shared ((geometry p).threadId thread).cta)=some address.space at projected
  refine Or.inl ⟨⟨_,spaceEq.trans (Option.some.inj projected).symm⟩,sizeEq.trans two,?_⟩
  simpa only [baseEq,two] using aligned

theorem made_matrix_prefix_access (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2) (offset : Nat)
    (payload : EncodedScalar) (access : MemoryAccess SymbolicByte)
    (span : offset+payload.size≤p.byteLength (matrixInputBuffer role))
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .global
      (BitVec.ofNat 64 ((p.pointer (matrixInputBuffer role)).toNat+offset)) payload payload.size=.ok access) :
    PrefixAccess p initial access:=by
  right
  intro byte value written
  obtain ⟨index,layout,_⟩:=(access.atPhysical_iff_index (memory p initial).layout byte value).mp written
  have expected:=source_access_byte_layout p initial a b pre thread (matrixInputBuffer role) offset payload access span made index
  have equal:=congrArg PhysicalByte.allocation (Option.some.inj (layout.symm.trans expected))
  fin_cases role <;> simp [matrixInputBuffer,Buffer.allocation] at equal <;> exact ⟨by omega,by omega⟩

theorem made_descriptor_prefix_access (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (role : Fin 2) (map : TensorMap2D)
    (access : MemoryAccess SymbolicByte)
    (made : MachineState.makeMemoryAccess (memory p initial) ((geometry p).threadId thread) .generic
      (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))
      ⟨128,by decide,fun i=>.tensorMapFragment map i⟩ 64=.ok access) : PrefixAccess p initial access:=by
  right
  intro byte value written
  obtain ⟨index,layout,_⟩:=(access.atPhysical_iff_index (memory p initial).layout byte value).mp written
  have expected:=descriptor_access_byte_layout p initial a b pre thread role map access made index
  have equal:=congrArg PhysicalByte.allocation (Option.some.inj (layout.symm.trans expected))
  simp only at equal
  exact ⟨by omega,by omega⟩

/-- Classification of one real incoming element, with its actual in-bounds
source or zero-fill branch. All source offsets are derived from the host map. -/
theorem tma_element_prefix_access (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (oracle : Oracle) (state : MachineState)
    (spec : Tma2DInstruction) (role : Fin 2) (x y : Int) (destination : BitVec 64)
    (query nextQuery element : Nat) (reversed : List (List (Event SymbolicByte)))
    (piece : List (Event SymbolicByte)) (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (shared : spec.destinationSpace=.sharedCTA)
    (step : state.tmaElementStep (geometry p) thread (memory p initial) oracle spec (inputMap p role)
      x y destination (query,reversed) element=.ok (nextQuery,piece::reversed))
    (member : event∈piece) (memoryHere : event.memory?=some operation) :
    operation.wellFormed ∧ ∀ access,(operation.read=some access ∨ operation.write=some access) →
      PrefixAccess p initial access:=by
  have elementSize : (inputMap p role).element.bytes=2:=by fin_cases role <;> rfl
  cases source : (inputMap p role).sourceByte x y
      (element%(inputMap p role).boxWidth) (element/(inputMap p role).boxWidth) with
  | none=>
    obtain ⟨write,made,_,pieces⟩:=MachineState.tmaElementStep_oob_provenance
      state (geometry p) thread (memory p initial) oracle spec (inputMap p role)
      x y destination query nextQuery element reversed (piece::reversed) source step
    have pieceEq:=(List.cons.inj pieces).1
    rw [pieceEq] at member
    have equal:=List.mem_singleton.mp member
    subst event
    cases memoryHere
    refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    intro access selected
    rcases selected with selected | selected
    · cases selected
    · cases selected
      rw [shared] at made
      exact made_shared_prefix_access p initial thread _ _ _ elementSize made
  | some raw=>
    obtain ⟨payload,read,write,bytes,madeRead,madeWrite,queries,pieces⟩:=
      MachineState.tmaElementStep_inbounds_provenance state (geometry p) thread (memory p initial) oracle
        spec (inputMap p role) x y destination query nextQuery element raw reversed (piece::reversed) source step
    have two : payload.size=2:=
      (MachineState.readMemoryBytes_size (memory p initial) ((geometry p).threadId thread) oracle query
        .global _ _ _ payload nextQuery bytes).trans elementSize
    have pieceEq:=(List.cons.inj pieces).1
    rw [pieceEq] at member
    rcases List.mem_cons.mp member with equal | last
    · subst event
      cases memoryHere
      refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
      intro access selected
      rcases selected with selected | selected
      · cases selected
        obtain ⟨offset,address,span⟩:=input_map_source_span p role x y _ _ raw source
        rw [address] at madeRead
        exact made_matrix_prefix_access p initial a b pre thread role offset payload read (by simpa only [two] using span) madeRead
      · cases selected
    · have equal:=List.mem_singleton.mp last
      subst event
      cases memoryHere
      refine ⟨by simp [MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
      intro access selected
      rcases selected with selected | selected
      · cases selected
      · cases selected
        rw [shared] at madeWrite
        exact made_shared_prefix_access p initial thread _ payload write two madeWrite

#print axioms made_shared_prefix_access
#print axioms made_matrix_prefix_access
#print axioms made_descriptor_prefix_access
#print axioms tma_element_prefix_access
end HopperMatmulParam
