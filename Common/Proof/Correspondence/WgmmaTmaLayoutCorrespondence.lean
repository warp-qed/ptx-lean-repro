import Common.Proof.Execution.Collectives.TmaDataRules
import Common.Proof.Correspondence.WgmmaCanonicalSpecification
import Common.Proof.Execution.Collectives.WgmmaPatternPhaseRules
import Common.Proof.Execution.Collectives.WgmmaSharedReadRules
import Common.PTX.Base.Layouts.TensorMap

namespace PTX.Model

/-- A row-major TMA producer using a full swizzle-width row is compatible
with K-major canonical addressing when the eight-row stride matches.
The ignored leading field is left arbitrary; no Kernel contract is changed. -/
theorem wgmma_swizzled_k_row_major_offset (mode : Swizzle16Mode)
    (swizzled : mode ≠ .none) (leading row column : Nat) :
    wgmmaCanonicalByteOffset .b16 .k mode leading (8 * mode.widthBytes) row column =
      row * mode.widthBytes + 2 * column := by
  cases mode <;>
    simp_all [wgmmaCanonicalByteOffset, WgmmaElementSize.bytes, Swizzle16Mode.widthBytes] <;> omega

/-- TMA's absolute permutation and WGMMA's relative-origin permutation agree
when the encoded origin is at a repeating-pattern boundary. This includes
the whole retained three-bit field without imposing base=0 on the model. -/
theorem wgmma_absolute_producer_phase (mode : Swizzle16Mode) (base : BitVec 3)
    (matchingPhase : (wgmmaEncodedPatternOrigin base).setWidth mode.patternLowBits =
      (0#64).setWidth mode.patternLowBits) (start offset : BitVec 64) :
    wgmmaAddressFromOffset mode base start offset = swizzle16 mode (start + offset) := by
  exact (wgmma_pattern_origin_periodic mode (wgmmaEncodedPatternOrigin base) 0#64
    (start + offset) matchingPhase).trans (by simp [wgmmaPatternPermutation])

/-- Exact phase criterion for equality of the two complete address
functions. The finite check concerns only the three encoded phase bits;
start and offset stay universally quantified, not sampled addresses. -/
theorem wgmma_absolute_producer_phase_iff (mode : Swizzle16Mode) (base : BitVec 3) :
    (∀ start offset, wgmmaAddressFromOffset mode base start offset =
      swizzle16 mode (start + offset)) ↔
    (wgmmaEncodedPatternOrigin base).setWidth mode.patternLowBits =
      (0#64).setWidth mode.patternLowBits := by
  constructor
  · intro agreement
    have tested := agreement (wgmmaEncodedPatternOrigin base) 0#64
    have cover : ∀ b : BitVec 3, b = 0#3 ∨ b = 1#3 ∨ b = 2#3 ∨ b = 3#3 ∨
        b = 4#3 ∨ b = 5#3 ∨ b = 6#3 ∨ b = 7#3 := by decide
    have choices := cover base
    cases mode <;> rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals revert tested; decide
  · intro phase start offset
    exact wgmma_absolute_producer_phase mode base phase start offset

/-- All represented swizzled modes, arbitrary encoded start and leading,
and every row/column. Conditions describe matching actual producer and
consumer layouts; they are neither source admission nor extra Kernel Pre. -/
theorem wgmma_tma_row_major_address (descriptor : WgmmaDescriptor) (map : TensorMap2D)
    (twoBytes : map.element.bytes = 2)
    (mode : descriptor.fields.swizzle = map.swizzle)
    (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth * map.element.bytes = map.swizzle.widthBytes)
    (stride : descriptor.strideBytes.toNat = 8 * map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
        map.swizzle.patternLowBits = (0#64).setWidth map.swizzle.patternLowBits)
    (row column : Nat) :
    wgmmaOperandByteAddress descriptor .b16 .k row column =
      map.sharedByte descriptor.startBytes (row * map.boxWidth + column) := by
  dsimp only [wgmmaOperandByteAddress]
  rw [mode, stride, wgmma_swizzled_k_row_major_offset map.swizzle swizzled,
    wgmma_absolute_producer_phase map.swizzle descriptor.fields.base matchingPhase]
  unfold TensorMap2D.sharedByte
  congr 2
  congr 1
  rw [← rowWidth]
  simp only [twoBytes, Nat.add_mul, Nat.mul_assoc]
  omega

namespace MachineState

/-- Given actual successful producer/consumer accesses at the matched
addresses, their complete virtual footprints agree. Arbitrary Oracle bytes
are retained; equal addresses do not by themselves establish RF or visibility. -/
theorem wgmmaSharedRead_tma_footprint (environment : MemoryEnvironment)
    (issuer producer : ThreadId) (sameCTA : producer.cta = issuer.cta)
    (oracle : Oracle) (query : Nat) (descriptor : WgmmaDescriptor)
    (map : TensorMap2D) (twoBytes : map.element.bytes = 2)
    (format : FloatFormat) (formatWidth : format.bytes = 2)
    (mode : descriptor.fields.swizzle = map.swizzle) (swizzled : map.swizzle ≠ .none)
    (rowWidth : map.boxWidth * map.element.bytes = map.swizzle.widthBytes)
    (stride : descriptor.strideBytes.toNat = 8 * map.swizzle.widthBytes)
    (matchingPhase : (wgmmaEncodedPatternOrigin descriptor.fields.base).setWidth
        map.swizzle.patternLowBits = (0#64).setWidth map.swizzle.patternLowBits)
    (row column : Nat) (payload : EncodedScalar) (width : payload.size = 2)
    (write read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : makeMemoryAccess environment producer .sharedCTA
      (map.sharedByte descriptor.startBytes (row * map.boxWidth + column))
      payload payload.size = .ok write)
    (consumed : wgmmaSharedRead environment issuer oracle query format descriptor false row column =
      .ok (read, value)) :
    read.footprint.space = write.footprint.space ∧
      read.footprint.base = write.footprint.base ∧ read.footprint.size = write.footprint.size := by
  have readMade := wgmmaSharedRead_actual_access environment issuer oracle query format
    descriptor false row column read value consumed
  change makeMemoryAccess environment issuer .sharedCTA
    (wgmmaOperandByteAddress descriptor .b16 .k row column) _ _ = .ok read at readMade
  rw [wgmma_tma_row_major_address descriptor map twoBytes mode swizzled rowWidth stride matchingPhase] at readMade
  obtain ⟨readAddress, readResolved, readSpace, readBase, readSize, _⟩ :=
    makeMemoryAccess_sound environment issuer .sharedCTA _ _ _ read readMade
  obtain ⟨writeAddress, writeResolved, writeSpace, writeBase, writeSize, _⟩ :=
    makeMemoryAccess_sound environment producer .sharedCTA _ _ _ write produced
  have resolution : environment.addressing.resolve producer .sharedCTA
      (map.sharedByte descriptor.startBytes (row * map.boxWidth + column)) =
      environment.addressing.resolve issuer .sharedCTA
        (map.sharedByte descriptor.startBytes (row * map.boxWidth + column)) := by
    simp only [AddressModel.resolve, AddressModel.directTarget, sameCTA]
  rw [resolution] at writeResolved
  have same : readAddress = writeAddress := Option.some.inj (readResolved.symm.trans writeResolved)
  exact ⟨readSpace.trans ((congrArg ByteAddress.space same).trans writeSpace.symm),
    readBase.trans ((congrArg ByteAddress.offset same).trans writeBase.symm),
    readSize.trans (formatWidth.trans (width.symm.trans writeSize.symm))⟩

/-- The producer access is recovered from an actual successful TMA element,
including its OOB zero-fill branch. It is not assumed as a hand-built store.
The consumer can be any thread of that same CTA with a successful read. -/
theorem tma_element_wgmma_footprint (s : MachineState) (geometry : LaunchGeometry)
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
    (reversed nextReversed : List (List (Event SymbolicByte)))
    (read : MemoryAccess SymbolicByte) (value : ℝ)
    (produced : s.tmaElementStep geometry thread environment producerOracle spec map x y
      descriptor.startBytes (query, reversed) (row * map.boxWidth + column) =
        .ok (nextQuery, nextReversed))
    (consumed : wgmmaSharedRead environment issuer consumerOracle consumerQuery format
      descriptor false row column = .ok (read, value)) :
    ∃ write : MemoryAccess SymbolicByte,
      (⟨.asynchronous (geometry.threadId thread) s.instruction 0
          (2 * (row * map.boxWidth + column) + 2),
        .memory ⟨.gpuThread (geometry.threadId thread), .store,
          ⟨.weak, none, .async⟩, none, some write⟩⟩ : Event SymbolicByte) ∈ nextReversed.flatten ∧
      read.footprint.space = write.footprint.space ∧
      read.footprint.base = write.footprint.base ∧ read.footprint.size = write.footprint.size := by
  let element := row * map.boxWidth + column
  cases source : map.sourceByte x y (element % map.boxWidth) (element / map.boxWidth) with
  | none =>
      obtain ⟨write, made, cursor, events⟩ := tmaElementStep_oob_provenance
        s geometry thread environment producerOracle spec map x y descriptor.startBytes
        query nextQuery element reversed nextReversed source produced
      rw [space] at made
      have width : map.element.bytes = 2 := twoBytes
      refine ⟨write, ?_, ?_⟩
      · simp [events, element]
      · exact wgmmaSharedRead_tma_footprint environment issuer (geometry.threadId thread) sameCTA
          consumerOracle consumerQuery descriptor map twoBytes format formatWidth mode swizzled rowWidth stride matchingPhase
          row column _ width write read value made consumed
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
      · exact wgmmaSharedRead_tma_footprint environment issuer (geometry.threadId thread) sameCTA
          consumerOracle consumerQuery descriptor map twoBytes format formatWidth mode swizzled rowWidth stride matchingPhase
          row column payload widthTwo write read value made consumed

#print axioms tma_element_wgmma_footprint

end MachineState
#print axioms wgmma_swizzled_k_row_major_offset
#print axioms wgmma_absolute_producer_phase
#print axioms wgmma_absolute_producer_phase_iff
#print axioms wgmma_tma_row_major_address
#print axioms MachineState.wgmmaSharedRead_tma_footprint
end PTX.Model
