import Common.Proof.Correspondence.WgmmaMnTmaLayoutCorrespondence
import Common.Proof.Execution.Collectives.TmaElementReachabilityRules

namespace PTX.Model

/-- MN-major swizzled canonical atoms have W/2 half elements along MN
and eight positions along K. Neither outer stride is fixed here. -/
theorem wgmma_swizzled_mn_tile_offset (mode : Swizzle16Mode) (swizzled : mode≠.none)
    (leading stride mn k : Nat) :
    wgmmaCanonicalByteOffset .b16 .mn mode leading stride mn k=
      (mn/(mode.widthBytes/2))*leading+(k/8)*stride+
        (k%8)*mode.widthBytes+2*(mn%(mode.widthBytes/2)) := by
  cases mode <;>
    simp_all [wgmmaCanonicalByteOffset,WgmmaElementSize.bytes,Swizzle16Mode.widthBytes] <;> omega

/-- A producer tile starts at the actual canonical atom selected by both
outer coordinates. This comparison helper never edits the descriptor. -/
def wgmmaMnProducerTileStart (descriptor : WgmmaDescriptor) (boxWidth mn k : Nat) : BitVec 64 :=
  descriptor.startBytes+BitVec.ofNat 64
    ((mn/boxWidth)*descriptor.leadingBytes.toNat+(k/8)*descriptor.strideBytes.toNat)

/-- TMA's physical row is the inner K coordinate; its column is inner MN. -/
def wgmmaMnProducerTileIndex (boxWidth mn k : Nat) : Nat :=
  (k%8)*boxWidth+(mn%boxWidth)

/-- A full-width eight-row atom contains every selected local element.
Outer MN and K coordinates remain arbitrary. -/
theorem wgmma_mn_tile_index_bound (boxWidth : Nat) (positive : 0<boxWidth) (mn k : Nat) :
    wgmmaMnProducerTileIndex boxWidth mn k<boxWidth*8 := by
  have column := Nat.mod_lt mn positive
  have row := Nat.mod_lt k (by decide : 0<8)
  unfold wgmmaMnProducerTileIndex
  calc
    _<(k%8)*boxWidth+boxWidth := Nat.add_lt_add_left column _
    _=(k%8+1)*boxWidth := by simp only [Nat.add_mul,Nat.one_mul]
    _≤8*boxWidth := Nat.mul_le_mul_right boxWidth (by omega)
    _=boxWidth*8 := Nat.mul_comm _ _

/-- Arbitrary LBO/SBO, arbitrary MN/K, and the entire retained start/base.
Each TMA destination is the corresponding eight-row canonical atom, not
an incorrectly assumed contiguous full matrix. Equal addresses do not
assert values, RF, completion or visibility. -/
theorem wgmma_tma_mn_tile_address (descriptor : WgmmaDescriptor) (map : TensorMap2D)
    (twoBytes : map.element.bytes=2) (mode : descriptor.fields.swizzle=map.swizzle)
    (swizzled : map.swizzle≠.none)
    (rowWidth : map.boxWidth*map.element.bytes=map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
      map.swizzle.patternLowBits=(0#64).setWidth map.swizzle.patternLowBits)
    (mn k : Nat) :
    wgmmaOperandByteAddress descriptor .b16 .mn mn k=
      map.sharedByte (wgmmaMnProducerTileStart descriptor map.boxWidth mn k)
        (wgmmaMnProducerTileIndex map.boxWidth mn k) := by
  have width : map.swizzle.widthBytes/2=map.boxWidth := by rw [←rowWidth,twoBytes];omega
  dsimp only [wgmmaOperandByteAddress]
  rw [mode,wgmma_swizzled_mn_tile_offset map.swizzle swizzled,width,
    wgmma_absolute_producer_phase map.swizzle descriptor.fields.base matchingPhase]
  unfold TensorMap2D.sharedByte wgmmaMnProducerTileStart wgmmaMnProducerTileIndex
  have offset :
      (mn/map.boxWidth)*descriptor.leadingBytes.toNat+(k/8)*descriptor.strideBytes.toNat+
          (k%8)*map.swizzle.widthBytes+2*(mn%map.boxWidth)=
        ((mn/map.boxWidth)*descriptor.leadingBytes.toNat+(k/8)*descriptor.strideBytes.toNat)+
          ((k%8)*map.boxWidth+mn%map.boxWidth)*map.element.bytes := by
    rw [←rowWidth,twoBytes]
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  rw [offset,BitVec.ofNat_add,BitVec.add_assoc]

namespace MachineState

/-- Given actual successful producer/consumer accesses at the matched
addresses, their complete virtual footprints agree. Arbitrary Oracle bytes
are retained; equal addresses do not by themselves establish RF or visibility. -/
theorem wgmmaSharedRead_tma_mn_tile_footprint (environment : MemoryEnvironment)
    (issuer producer : ThreadId) (sameCTA : producer.cta = issuer.cta)
    (oracle : Oracle) (query : Nat) (descriptor : WgmmaDescriptor)
    (map : TensorMap2D) (twoBytes : map.element.bytes = 2)
    (format : FloatFormat) (formatWidth : format.bytes = 2)
    (mode : descriptor.fields.swizzle = map.swizzle) (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth * map.element.bytes = map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
        map.swizzle.patternLowBits = (0#64).setWidth map.swizzle.patternLowBits)
    (mn k : Nat) (payload : EncodedScalar) (width : payload.size = 2)
    (write read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : makeMemoryAccess environment producer .sharedCTA
      (map.sharedByte (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) (wgmmaMnProducerTileIndex map.boxWidth mn k))
      payload payload.size = .ok write)
    (consumed : wgmmaSharedRead environment issuer oracle query format descriptor true mn k =
      .ok (read, value)) :
    read.footprint.space = write.footprint.space ∧
      read.footprint.base = write.footprint.base ∧ read.footprint.size = write.footprint.size := by
  have readMade := wgmmaSharedRead_actual_access environment issuer oracle query format
    descriptor true mn k read value consumed
  change makeMemoryAccess environment issuer .sharedCTA
    (wgmmaOperandByteAddress descriptor .b16 .mn mn k) _ _ = .ok read at readMade
  rw [wgmma_tma_mn_tile_address descriptor map twoBytes mode swizzled rowWidth matchingPhase mn k] at readMade
  obtain ⟨readAddress, readResolved, readSpace, readBase, readSize, _⟩ :=
    makeMemoryAccess_sound environment issuer .sharedCTA _ _ _ read readMade
  obtain ⟨writeAddress, writeResolved, writeSpace, writeBase, writeSize, _⟩ :=
    makeMemoryAccess_sound environment producer .sharedCTA _ _ _ write produced
  have resolution : environment.addressing.resolve producer .sharedCTA
      (map.sharedByte (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) (wgmmaMnProducerTileIndex map.boxWidth mn k)) =
      environment.addressing.resolve issuer .sharedCTA
        (map.sharedByte (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) (wgmmaMnProducerTileIndex map.boxWidth mn k)) := by
    simp only [AddressModel.resolve, AddressModel.directTarget, sameCTA]
  rw [resolution] at writeResolved
  have same : readAddress = writeAddress := Option.some.inj (readResolved.symm.trans writeResolved)
  exact ⟨readSpace.trans ((congrArg ByteAddress.space same).trans writeSpace.symm),
    readBase.trans ((congrArg ByteAddress.offset same).trans writeBase.symm),
    readSize.trans (formatWidth.trans (width.symm.trans writeSize.symm))⟩

/-- The producer access is recovered from an actual successful TMA element,
including its OOB zero-fill branch at the corresponding MN/K tile.
It is not assumed as a hand-built store.
The consumer can be any thread of that same CTA with a successful read. -/
theorem tma_element_wgmma_mn_tile_footprint (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (producerOracle consumerOracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (descriptor : WgmmaDescriptor)
    (twoBytes : map.element.bytes = 2) (format : FloatFormat)
    (formatWidth : format.bytes = 2) (mode : descriptor.fields.swizzle = map.swizzle)
    (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth * map.element.bytes = map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
        map.swizzle.patternLowBits = (0#64).setWidth map.swizzle.patternLowBits)
    (space : spec.destinationSpace = .sharedCTA) (issuer : ThreadId)
    (sameCTA : (geometry.threadId thread).cta = issuer.cta)
    (x y : Int) (mn k query nextQuery consumerQuery : Nat)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : s.tmaElementStep geometry thread environment producerOracle spec map x y
      (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) (query, reversed) (wgmmaMnProducerTileIndex map.boxWidth mn k) =
        .ok (nextQuery, nextReversed))
    (consumed : wgmmaSharedRead environment issuer consumerOracle consumerQuery format
      descriptor true mn k = .ok (read, value)) :
    ∃ (write : MemoryAccess SymbolicByte) (piece : List (Event SymbolicByte)),
      nextReversed=piece::reversed ∧
      (⟨.asynchronous (geometry.threadId thread) s.instruction 0
          (2 * (wgmmaMnProducerTileIndex map.boxWidth mn k) + 2),
        .memory ⟨.gpuThread (geometry.threadId thread), .store,
          ⟨.weak, none, .async⟩, none, some write⟩⟩ : Event SymbolicByte) ∈ piece ∧
      read.footprint.space = write.footprint.space ∧
      read.footprint.base = write.footprint.base ∧ read.footprint.size = write.footprint.size := by
  let element := wgmmaMnProducerTileIndex map.boxWidth mn k
  cases source : map.sourceByte x y (element % map.boxWidth) (element / map.boxWidth) with
  | none =>
      obtain ⟨write, made, cursor, events⟩ := tmaElementStep_oob_provenance
        s geometry thread environment producerOracle spec map x y (wgmmaMnProducerTileStart descriptor map.boxWidth mn k)
        query nextQuery element reversed nextReversed source produced
      rw [space] at made
      have width : map.element.bytes = 2 := twoBytes
      refine ⟨write, _, events, by simp [element], ?_⟩
      exact wgmmaSharedRead_tma_mn_tile_footprint environment issuer (geometry.threadId thread) sameCTA
        consumerOracle consumerQuery descriptor map twoBytes format formatWidth mode swizzled rowWidth matchingPhase
        mn k _ width write read value made consumed
  | some address =>
      obtain ⟨payload, sourceRead, write, answer, madeSource, made, cursor, events⟩ :=
        tmaElementStep_inbounds_provenance s geometry thread environment producerOracle spec map x y
          (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) query nextQuery element address reversed nextReversed source produced
      rw [space] at made
      have width := readMemoryBytes_size environment (geometry.threadId thread) producerOracle query
        .global (BitVec.ofNat 64 address) map.element.bytes map.element.bytes_positive payload nextQuery answer
      have widthTwo : payload.size = 2 := width.trans twoBytes
      refine ⟨write, _, events, by simp [element], ?_⟩
      exact wgmmaSharedRead_tma_mn_tile_footprint environment issuer (geometry.threadId thread) sameCTA
        consumerOracle consumerQuery descriptor map twoBytes format formatWidth mode swizzled rowWidth matchingPhase
        mn k payload widthTwo write read value made consumed

/-- A successful ENTIRE eight-row transfer contains the selected actual
write, for every outer MN/K tile. The existing fold reachability theorem
supplies the real element execution; no manually assumed store is used. -/
theorem tma_tile_wgmma_mn_footprint (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (producerOracle consumerOracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (descriptor : WgmmaDescriptor)
    (twoBytes : map.element.bytes=2) (format : FloatFormat) (formatWidth : format.bytes=2)
    (mode : descriptor.fields.swizzle=map.swizzle) (swizzled : map.swizzle≠.none)
    (rowWidth : map.boxWidth*map.element.bytes=map.swizzle.widthBytes) (rows : map.rows=8)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
      map.swizzle.patternLowBits=(0#64).setWidth map.swizzle.patternLowBits)
    (space : spec.destinationSpace=.sharedCTA) (issuer : ThreadId)
    (sameCTA : (geometry.threadId thread).cta=issuer.cta)
    (x y : Int) (mn k firstQuery nextQuery consumerQuery : Nat) (events : List (Event SymbolicByte))
    (read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : s.tma2DElements geometry thread environment producerOracle spec map x y
      (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) firstQuery=.ok (nextQuery,events))
    (consumed : wgmmaSharedRead environment issuer consumerOracle consumerQuery format
      descriptor true mn k=.ok (read,value)) :
    ∃ write : MemoryAccess SymbolicByte,
      (⟨.asynchronous (geometry.threadId thread) s.instruction 0
          (2*wgmmaMnProducerTileIndex map.boxWidth mn k+2),
        .memory ⟨.gpuThread (geometry.threadId thread),.store,⟨.weak,none,.async⟩,none,some write⟩⟩ :
        Event SymbolicByte)∈events ∧ read.footprint.space=write.footprint.space ∧
        read.footprint.base=write.footprint.base ∧ read.footprint.size=write.footprint.size := by
  have positive : 0<map.boxWidth := by
    have widthPositive : 0<map.swizzle.widthBytes := by cases map.swizzle <;> decide
    rw [←rowWidth,twoBytes] at widthPositive
    omega
  have bound : wgmmaMnProducerTileIndex map.boxWidth mn k<map.elements := by
    simpa only [TensorMap2D.elements,rows] using wgmma_mn_tile_index_bound map.boxWidth positive mn k
  obtain ⟨query,reversed,n,piece,step,retained⟩ := tma2DElements_has_actual_element
    s geometry thread environment producerOracle spec map x y
    (wgmmaMnProducerTileStart descriptor map.boxWidth mn k) nextQuery events produced
    (wgmmaMnProducerTileIndex map.boxWidth mn k) bound
  obtain ⟨write,emitted,equal,member,footprint⟩ := tma_element_wgmma_mn_tile_footprint
    s geometry thread environment producerOracle consumerOracle spec map descriptor twoBytes format formatWidth
    mode swizzled rowWidth matchingPhase space issuer sameCTA x y mn k query n consumerQuery
    reversed (piece::reversed) read value step consumed
  have same : piece=emitted := (List.cons.inj equal).1
  exact ⟨write,retained (by rw [same];exact member),footprint⟩

#print axioms tma_tile_wgmma_mn_footprint
#print axioms tma_element_wgmma_mn_tile_footprint
end MachineState
#print axioms wgmma_swizzled_mn_tile_offset
#print axioms wgmma_mn_tile_index_bound
#print axioms wgmma_tma_mn_tile_address
end PTX.Model
