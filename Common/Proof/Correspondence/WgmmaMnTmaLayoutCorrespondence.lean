import Common.Proof.Correspondence.WgmmaTmaLayoutCorrespondence

namespace PTX.Model

/-- A column-major producer for the MN-major consumer stores each physical
row along MN. Only the MN coordinate is bounded by the full swizzle row;
the reduction coordinate and leading field remain arbitrary. -/
theorem wgmma_swizzled_mn_column_major_offset (mode : Swizzle16Mode)
    (swizzled : mode ≠ .none) (leading mn k : Nat)
    (rowBound : 2*mn < mode.widthBytes) :
    wgmmaCanonicalByteOffset .b16 .mn mode leading (8*mode.widthBytes) mn k =
      k*mode.widthBytes+2*mn := by
  cases mode with
  | none => exact False.elim (swizzled rfl)
  | b32 =>
      have bound : mn<16 := by simp only [Swizzle16Mode.widthBytes] at rowBound;omega
      simp [wgmmaCanonicalByteOffset,WgmmaElementSize.bytes,Swizzle16Mode.widthBytes,
        Nat.mod_eq_of_lt bound,Nat.div_eq_of_lt bound]
      omega
  | b64 =>
      have bound : mn<32 := by simp only [Swizzle16Mode.widthBytes] at rowBound;omega
      simp [wgmmaCanonicalByteOffset,WgmmaElementSize.bytes,Swizzle16Mode.widthBytes,
        Nat.mod_eq_of_lt bound,Nat.div_eq_of_lt bound]
      omega
  | b128 =>
      have bound : mn<64 := by simp only [Swizzle16Mode.widthBytes] at rowBound;omega
      simp [wgmmaCanonicalByteOffset,WgmmaElementSize.bytes,Swizzle16Mode.widthBytes,
        Nat.mod_eq_of_lt bound,Nat.div_eq_of_lt bound]
      omega

/-- The actual TMA producer is row-major in its own coordinates (k,MN),
which is column-major for the consumed matrix (MN,k). These layout premises
are not new admission rules or Kernel preconditions. -/
theorem wgmma_tma_column_major_address (descriptor : WgmmaDescriptor) (map : TensorMap2D)
    (twoBytes : map.element.bytes=2) (mode : descriptor.fields.swizzle=map.swizzle)
    (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth*map.element.bytes=map.swizzle.widthBytes)
    (stride : descriptor.strideBytes.toNat=8*map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
      map.swizzle.patternLowBits=(0#64).setWidth map.swizzle.patternLowBits)
    (row column : Nat) (rowBound : row<map.boxWidth) :
    wgmmaOperandByteAddress descriptor .b16 .mn row column=
      map.sharedByte descriptor.startBytes (column*map.boxWidth+row) := by
  have bounded : 2*row<map.swizzle.widthBytes := by rw [←rowWidth,twoBytes];omega
  dsimp only [wgmmaOperandByteAddress]
  rw [mode,stride,wgmma_swizzled_mn_column_major_offset map.swizzle swizzled _ _ _ bounded,
    wgmma_absolute_producer_phase map.swizzle descriptor.fields.base matchingPhase]
  unfold TensorMap2D.sharedByte
  congr 2
  congr 1
  rw [←rowWidth]
  simp only [twoBytes,Nat.add_mul,Nat.mul_assoc]
  omega

namespace MachineState

/-- Given actual successful producer/consumer accesses at the matched
addresses, their complete virtual footprints agree. Arbitrary Oracle bytes
are retained; equal addresses do not by themselves establish RF or visibility. -/
theorem wgmmaSharedRead_tma_column_major_footprint (environment : MemoryEnvironment)
    (issuer producer : ThreadId) (sameCTA : producer.cta = issuer.cta)
    (oracle : Oracle) (query : Nat) (descriptor : WgmmaDescriptor)
    (map : TensorMap2D) (twoBytes : map.element.bytes = 2)
    (format : FloatFormat) (formatWidth : format.bytes = 2)
    (mode : descriptor.fields.swizzle = map.swizzle) (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth * map.element.bytes = map.swizzle.widthBytes)
    (stride : descriptor.strideBytes.toNat = 8 * map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
        map.swizzle.patternLowBits = (0#64).setWidth map.swizzle.patternLowBits)
    (row column : Nat) (rowBound : row<map.boxWidth) (payload : EncodedScalar) (width : payload.size = 2)
    (write read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : makeMemoryAccess environment producer .sharedCTA
      (map.sharedByte descriptor.startBytes (column * map.boxWidth + row))
      payload payload.size = .ok write)
    (consumed : wgmmaSharedRead environment issuer oracle query format descriptor true row column =
      .ok (read, value)) :
    read.footprint.space = write.footprint.space ∧
      read.footprint.base = write.footprint.base ∧ read.footprint.size = write.footprint.size := by
  have readMade := wgmmaSharedRead_actual_access environment issuer oracle query format
    descriptor true row column read value consumed
  change makeMemoryAccess environment issuer .sharedCTA
    (wgmmaOperandByteAddress descriptor .b16 .mn row column) _ _ = .ok read at readMade
  rw [wgmma_tma_column_major_address descriptor map twoBytes mode swizzled rowWidth stride matchingPhase row column rowBound] at readMade
  obtain ⟨readAddress, readResolved, readSpace, readBase, readSize, _⟩ :=
    makeMemoryAccess_sound environment issuer .sharedCTA _ _ _ read readMade
  obtain ⟨writeAddress, writeResolved, writeSpace, writeBase, writeSize, _⟩ :=
    makeMemoryAccess_sound environment producer .sharedCTA _ _ _ write produced
  have resolution : environment.addressing.resolve producer .sharedCTA
      (map.sharedByte descriptor.startBytes (column * map.boxWidth + row)) =
      environment.addressing.resolve issuer .sharedCTA
        (map.sharedByte descriptor.startBytes (column * map.boxWidth + row)) := by
    simp only [AddressModel.resolve, AddressModel.directTarget, sameCTA]
  rw [resolution] at writeResolved
  have same : readAddress = writeAddress := Option.some.inj (readResolved.symm.trans writeResolved)
  exact ⟨readSpace.trans ((congrArg ByteAddress.space same).trans writeSpace.symm),
    readBase.trans ((congrArg ByteAddress.offset same).trans writeBase.symm),
    readSize.trans (formatWidth.trans (width.symm.trans writeSize.symm))⟩

/-- The producer access is recovered from an actual successful TMA element,
including its OOB zero-fill branch. It is not assumed as a hand-built store.
The consumer can be any thread of that same CTA with a successful read. -/
theorem tma_element_wgmma_column_major_footprint (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (producerOracle consumerOracle : Oracle) (spec : Tma2DInstruction)
    (map : TensorMap2D) (descriptor : WgmmaDescriptor)
    (twoBytes : map.element.bytes = 2) (format : FloatFormat)
    (formatWidth : format.bytes = 2) (mode : descriptor.fields.swizzle = map.swizzle)
    (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth * map.element.bytes = map.swizzle.widthBytes)
    (stride : descriptor.strideBytes.toNat = 8 * map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
        map.swizzle.patternLowBits = (0#64).setWidth map.swizzle.patternLowBits)
    (space : spec.destinationSpace = .sharedCTA) (issuer : ThreadId)
    (sameCTA : (geometry.threadId thread).cta = issuer.cta)
    (x y : Int) (row column query nextQuery consumerQuery : Nat)
    (rowBound : row<map.boxWidth)
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : s.tmaElementStep geometry thread environment producerOracle spec map x y
      descriptor.startBytes (query, reversed) (column * map.boxWidth + row) =
        .ok (nextQuery, nextReversed))
    (consumed : wgmmaSharedRead environment issuer consumerOracle consumerQuery format
      descriptor true row column = .ok (read, value)) :
    ∃ write : MemoryAccess SymbolicByte,
      (⟨.asynchronous (geometry.threadId thread) s.instruction 0
          (2 * (column * map.boxWidth + row) + 2),
        .memory ⟨.gpuThread (geometry.threadId thread), .store,
          ⟨.weak, none, .async⟩, none, some write⟩⟩ : Event SymbolicByte) ∈ nextReversed.flatten ∧
      read.footprint.space = write.footprint.space ∧
      read.footprint.base = write.footprint.base ∧ read.footprint.size = write.footprint.size := by
  let element := column * map.boxWidth + row
  cases source : map.sourceByte x y (element % map.boxWidth) (element / map.boxWidth) with
  | none =>
      obtain ⟨write, made, cursor, events⟩ := tmaElementStep_oob_provenance
        s geometry thread environment producerOracle spec map x y descriptor.startBytes
        query nextQuery element reversed nextReversed source produced
      rw [space] at made
      have width : map.element.bytes = 2 := twoBytes
      refine ⟨write, ?_, ?_⟩
      · simp [events, element]
      · exact wgmmaSharedRead_tma_column_major_footprint environment issuer (geometry.threadId thread) sameCTA
          consumerOracle consumerQuery descriptor map twoBytes format formatWidth mode swizzled rowWidth stride matchingPhase
          row column rowBound _ width write read value made consumed
  | some address =>
      obtain ⟨payload, sourceRead, write, answer, madeSource, made, cursor, events⟩ :=
        tmaElementStep_inbounds_provenance s geometry thread environment producerOracle spec map x y
          descriptor.startBytes query nextQuery element address reversed nextReversed source produced
      rw [space] at made
      have width := readMemoryBytes_size environment (geometry.threadId thread) producerOracle query
        .global (BitVec.ofNat 64 address) map.element.bytes map.element.bytes_positive payload nextQuery answer
      have widthTwo : payload.size = 2 := width.trans twoBytes
      refine ⟨write, ?_, ?_⟩
      · simp [events, element]
      · exact wgmmaSharedRead_tma_column_major_footprint environment issuer (geometry.threadId thread) sameCTA
          consumerOracle consumerQuery descriptor map twoBytes format formatWidth mode swizzled rowWidth stride matchingPhase
          row column rowBound payload widthTwo write read value made consumed

#print axioms tma_element_wgmma_column_major_footprint
end MachineState
#print axioms wgmma_swizzled_mn_column_major_offset
#print axioms wgmma_tma_column_major_address
#print axioms MachineState.wgmmaSharedRead_tma_column_major_footprint
end PTX.Model
