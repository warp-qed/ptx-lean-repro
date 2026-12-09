import Common.PTX.Semantics.WgmmaMachine
import Common.Proof.Execution.Memory.MemoryAccessRules
import Common.Proof.Values.BitVectorPerturbation

namespace PTX.Model
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Swizzle changes1,2or3 sector-index bits,using the row counter in
128-byte units. Nonzero base is a phase of that counter,not a byte offset
added to the descriptor's matrix start. -/
def Swizzle16Mode.rowPhaseMask : Swizzle16Mode → BitVec 64
  | .none=>0#64 | .b32=>1#64 | .b64=>3#64 | .b128=>7#64

/-- An explicit row/sector expression for the current nonzero-base
interpretation: subtract the base row modulo the mode's phase count,
then XOR the resulting phase into the16-byte sector index. This has no
call to wgmmaPatternPermutation/swizzle16 and covers every3bit field. -/
def wgmmaRowPhaseAddress (mode : Swizzle16Mode) (base : BitVec 3)
    (rawAddress : BitVec 64) : BitVec 64 :=
  rawAddress ^^^
    ((((rawAddress >>> 7) - base.zeroExtend 64) &&& mode.rowPhaseMask) <<< 4)

theorem wgmma_encoded_origin_eq_shift (base : BitVec 3) :
    wgmmaEncodedPatternOrigin base = base.zeroExtend 64 <<< 7 := by
  apply BitVec.eq_of_toNat_eq
  have bound:=base.isLt
  simp only [wgmmaEncodedPatternOrigin,BitVec.toNat_ofNat,
    BitVec.toNat_shiftLeft,BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.shiftLeft_eq]
  omega

#print axioms wgmma_encoded_origin_eq_shift

/-- Bits of the byte address defining one complete repeating period. -/
def Swizzle16Mode.patternLowBits : Swizzle16Mode → Nat
  | .none=>0 | .b32=>8 | .b64=>9 | .b128=>10

private theorem swizzle_mask_small (mode : Swizzle16Mode) (address : BitVec 64) :
    (((address &&& mode.sourceMask) >>> 3).toNat < 128) := by
  have bound : (address.toNat &&& mode.sourceMask.toNat) ≤ mode.sourceMask.toNat :=
    Nat.and_le_right
  cases mode <;>
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_and,
      Swizzle16Mode.sourceMask,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow] at bound ⊢ <;>
    omega

private theorem swizzle_mask_eq_of_same_phase (mode : Swizzle16Mode)
    (first second : BitVec 64)
    (samePhase : first.setWidth mode.patternLowBits =
      second.setWidth mode.patternLowBits) :
    ((first &&& mode.sourceMask) >>> 3) =
      ((second &&& mode.sourceMask) >>> 3) := by
  have sameNat:=congrArg BitVec.toNat samePhase
  simp only [BitVec.toNat_setWidth] at sameNat
  have small : mode.sourceMask.toNat < 2^mode.patternLowBits := by
    cases mode <;> decide
  have sameAnd:=nat_and_eq_of_same_low first.toNat second.toNat
    mode.sourceMask.toNat mode.patternLowBits small sameNat
  apply BitVec.eq_of_toNat_eq
  simpa only [BitVec.toNat_ushiftRight,BitVec.toNat_and] using
    congrArg (· >>> 3) sameAnd

private theorem swizzle_mask_eq_row_bits (mode : Swizzle16Mode) (address : BitVec 64) :
    ((address &&& mode.sourceMask) >>> 3) =
      (((address >>> 7) &&& mode.rowPhaseMask) <<< 4) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases mode <;>
    simp [Swizzle16Mode.sourceMask,Swizzle16Mode.rowPhaseMask]

private theorem swizzle_change_eq_of_same_phase (mode : Swizzle16Mode)
    (first second : BitVec 64)
    (samePhase : first.setWidth mode.patternLowBits =
      second.setWidth mode.patternLowBits) :
    swizzle16 mode first-first = swizzle16 mode second-second := by
  have sameMask:=swizzle_mask_eq_of_same_phase mode first second samePhase
  have maskSmall:=swizzle_mask_small mode second
  cases mode with
  | none=>simp [swizzle16,Swizzle16Mode.sourceMask]
  | b32 | b64 | b128=>
    simp only [Swizzle16Mode.patternLowBits] at samePhase
    have sameLow : first.toNat%128=second.toNat%128 := by
      have sameNat:=congrArg BitVec.toNat samePhase
      simp only [BitVec.toNat_setWidth] at sameNat
      omega
    unfold swizzle16
    rw [sameMask]
    exact xor_low_seven_change first second _ maskSmall sameLow

/-- The selected origin is relevant only modulo the mode's repeating
period. High-word cancellation is proved algebraically, while the mask
comparison uses only the mode's low address bits. -/
theorem wgmma_pattern_origin_periodic (mode : Swizzle16Mode)
    (firstOrigin secondOrigin address : BitVec 64)
    (samePhase : firstOrigin.setWidth mode.patternLowBits =
      secondOrigin.setWidth mode.patternLowBits) :
    wgmmaPatternPermutation mode firstOrigin address =
      wgmmaPatternPermutation mode secondOrigin address := by
  have relativePhase :
      (address-firstOrigin).setWidth mode.patternLowBits =
        (address-secondOrigin).setWidth mode.patternLowBits := by
    have sameNat:=congrArg BitVec.toNat samePhase
    have firstBound:=firstOrigin.isLt
    have secondBound:=secondOrigin.isLt
    have addressBound:=address.isLt
    apply BitVec.eq_of_toNat_eq
    cases mode <;>
      simp only [Swizzle16Mode.patternLowBits,BitVec.toNat_setWidth,
        BitVec.toNat_sub] at sameNat ⊢ <;> omega
  unfold wgmmaPatternPermutation swizzle16
  rw [add_relative_xor_eq_change,add_relative_xor_eq_change]
  exact congrArg (address+·) (swizzle_change_eq_of_same_phase
    mode (address-firstOrigin) (address-secondOrigin) relativePhase)

#print axioms wgmma_pattern_origin_periodic

/-- Equality for all raw starts, offsets and three-bit base fields.
The row quotient is checked with natural-number arithmetic, so no
64-bit adder chain is sent to the SAT certificate checker. -/
theorem wgmma_address_eq_row_phase (mode : Swizzle16Mode)
    (base : BitVec 3) (start offset : BitVec 64) :
    wgmmaAddressFromOffset mode base start offset =
      wgmmaRowPhaseAddress mode base (start+offset) := by
  unfold wgmmaAddressFromOffset wgmmaPatternPermutation wgmmaRowPhaseAddress
  rw [wgmma_encoded_origin_eq_shift]
  generalize start+offset=address
  have baseBound:=base.isLt
  have addressBound:=address.isLt
  have baseNat : (base.zeroExtend 64).toNat=base.toNat := by
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth]
    omega
  have originNat : (base.zeroExtend 64 <<< 7).toNat=128*base.toNat := by
    simp only [BitVec.toNat_shiftLeft,baseNat,Nat.shiftLeft_eq]
    omega
  have sameLow :
      (address-(base.zeroExtend 64 <<< 7)).toNat%128=address.toNat%128 := by
    simp only [BitVec.toNat_sub,originNat]
    omega
  have rowPhase :
      ((address-(base.zeroExtend 64 <<< 7)) >>> 7).setWidth 3 =
        ((address >>> 7)-base.zeroExtend 64).setWidth 3 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,BitVec.toNat_sub,originNat,baseNat]
    omega
  have sameMask :
      (((address-(base.zeroExtend 64 <<< 7)) &&& mode.sourceMask) >>> 3) =
        ((((address >>> 7)-base.zeroExtend 64) &&& mode.rowPhaseMask) <<< 4) := by
    rw [swizzle_mask_eq_row_bits]
    have sameNat:=congrArg BitVec.toNat rowPhase
    simp only [BitVec.toNat_setWidth] at sameNat
    have small : mode.rowPhaseMask.toNat < 2^3 := by cases mode <;> decide
    have sameAnd:=nat_and_eq_of_same_low
      ((address-(base.zeroExtend 64 <<< 7)) >>> 7).toNat
      ((address >>> 7)-base.zeroExtend 64).toNat mode.rowPhaseMask.toNat 3 small sameNat
    have sameWord :
        ((address-(base.zeroExtend 64 <<< 7)) >>> 7) &&& mode.rowPhaseMask =
          ((address >>> 7)-base.zeroExtend 64) &&& mode.rowPhaseMask := by
      apply BitVec.eq_of_toNat_eq
      exact sameAnd
    rw [sameWord]
  unfold swizzle16
  rw [add_relative_xor_eq_change]
  have changeEq:=xor_low_seven_change
    (address-(base.zeroExtend 64 <<< 7)) address _
    (swizzle_mask_small mode (address-(base.zeroExtend 64 <<< 7))) sameLow
  rw [sameMask] at changeEq ⊢
  rw [changeEq,BitVec.add_comm,BitVec.sub_add_cancel]

#print axioms wgmma_address_eq_row_phase

/-- The ISA's zero-on-boundary exception is retained. In general only the
128-byte row origin is encoded;low7bits of a supplied byte position are
not recovered by a3bit phase field. -/
private theorem encoded_origin_residue_aux (period patternStart : Nat) (base : BitVec 3)
    (periodCase : period=256 ∨ period=512 ∨ period=1024)
    (encoded : some (if patternStart%period=0 then 0#3
      else BitVec.ofNat 3 ((patternStart/128)%8))=some base) :
    (128*base.toNat)%period=(128*(patternStart/128))%period := by
  have same:=Option.some.inj encoded
  by_cases boundary : patternStart%period=0
  · rw [ite_eq_left boundary] at same
    rw [←same]
    rcases periodCase with rfl | rfl | rfl
    all_goals
      simp only [BitVec.toNat_ofNat]
      omega
  · rw [ite_eq_right boundary] at same
    rw [←same]
    rcases periodCase with rfl | rfl | rfl
    all_goals
      simp only [BitVec.toNat_ofNat]
      omega

theorem wgmma_encoded_origin_row_residue (mode : Swizzle16Mode)
    (patternStart : Nat) (base : BitVec 3)
    (encoded : wgmmaBaseFromPatternStart mode patternStart=some base) :
    (128*base.toNat)%mode.patternBytes =
      (128*(patternStart/128))%mode.patternBytes := by
  cases mode with
  | none=>cases encoded
  | b32=>exact encoded_origin_residue_aux 256 patternStart base (Or.inl rfl) encoded
  | b64=>exact encoded_origin_residue_aux 512 patternStart base (Or.inr (Or.inl rfl)) encoded
  | b128=>exact encoded_origin_residue_aux 1024 patternStart base (Or.inr (Or.inr rfl)) encoded

/-- For a128-byte-aligned pattern row origin,the representative decoded
frombase has the SAME phase. This is a representation premise on a
pattern origin,not an addedKernelPre orrestriction tozero. -/
theorem wgmma_encoded_origin_residue (mode : Swizzle16Mode)
    (patternStart : Nat) (base : BitVec 3)
    (aligned : patternStart%128=0)
    (encoded : wgmmaBaseFromPatternStart mode patternStart=some base) :
    (128*base.toNat)%mode.patternBytes = patternStart%mode.patternBytes := by
  have row :128*(patternStart/128)=patternStart:=by omega
  simpa only [row] using wgmma_encoded_origin_row_residue mode patternStart base encoded

theorem wgmma_encoded_origin_same_low_bits (mode : Swizzle16Mode)
    (patternStart : Nat) (base : BitVec 3)
    (aligned : patternStart%128=0)
    (encoded : wgmmaBaseFromPatternStart mode patternStart=some base) :
    (wgmmaEncodedPatternOrigin base).setWidth mode.patternLowBits =
      (BitVec.ofNat 64 patternStart).setWidth mode.patternLowBits := by
  have residue:=wgmma_encoded_origin_residue mode patternStart base aligned encoded
  apply BitVec.eq_of_toNat_eq
  cases mode <;>
    simp only [Swizzle16Mode.patternLowBits,Swizzle16Mode.patternBytes,
      wgmmaEncodedPatternOrigin,BitVec.toNat_setWidth,BitVec.toNat_ofNat] at residue ⊢ <;>
    omega

/-- All encoded,aligned row origins give the same address as the current
decoder,including nonzero phases and origins above the first period.
This does not byitself certify which layout a hardware producer wrote. -/
theorem wgmma_address_eq_encoded_pattern (mode : Swizzle16Mode)
    (patternStart : Nat) (base : BitVec 3)
    (aligned : patternStart%128=0)
    (encoded : wgmmaBaseFromPatternStart mode patternStart=some base)
    (start offset : BitVec 64) :
    wgmmaAddressFromOffset mode base start offset =
      wgmmaPatternPermutation mode (BitVec.ofNat 64 patternStart) (start+offset) :=
  wgmma_pattern_origin_periodic mode _ _ _
    (wgmma_encoded_origin_same_low_bits mode patternStart base aligned encoded)

/-- The public descriptor address routine uses this fullfield phase
formula for either majororder andeveryrepresented scalar element size. -/
theorem wgmma_operand_address_eq_row_phase (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) (mn k : Nat) :
    wgmmaOperandByteAddress descriptor element major mn k =
      wgmmaRowPhaseAddress descriptor.fields.swizzle descriptor.fields.base
        (descriptor.startBytes+BitVec.ofNat 64
          (wgmmaCanonicalByteOffset element major descriptor.fields.swizzle
            descriptor.leadingBytes.toNat descriptor.strideBytes.toNat mn k)) := by
  exact wgmma_address_eq_row_phase _ _ _ _

#print axioms wgmma_encoded_origin_eq_shift
#print axioms wgmma_address_eq_row_phase
#print axioms wgmma_pattern_origin_periodic
#print axioms wgmma_encoded_origin_row_residue
#print axioms wgmma_encoded_origin_residue
#print axioms wgmma_encoded_origin_same_low_bits
#print axioms wgmma_address_eq_encoded_pattern
#print axioms wgmma_operand_address_eq_row_phase
namespace MachineState

/-- A successful actualsharedoperandread resolves the phase-derived raw
address andretains its existingallocation/width/payload checks. This
quantifies arbitraryOracle/query/descriptor,withoutfixing a read value. -/
theorem wgmmaSharedRead_row_phase_binding
    (environment : MemoryEnvironment) (issuer : ThreadId) (oracle : Oracle)
    (query : Nat) (format : FloatFormat) (descriptor : WgmmaDescriptor)
    (transpose : Bool) (mn k : Nat) (access : MemoryAccess SymbolicByte) (value : ℝ)
    (success : wgmmaSharedRead environment issuer oracle query format
      descriptor transpose mn k=.ok (access,value)) :
    ∃ address,
      environment.addressing.resolve issuer .sharedCTA
        (wgmmaRowPhaseAddress descriptor.fields.swizzle descriptor.fields.base
          (descriptor.startBytes+BitVec.ofNat 64
            (wgmmaCanonicalByteOffset .b16 (wgmmaMajorFromTranspose transpose)
              descriptor.fields.swizzle descriptor.leadingBytes.toNat
              descriptor.strideBytes.toNat mn k)))=some address ∧
      access.footprint.space=address.space ∧ access.footprint.base=address.offset ∧
      access.footprint.size=format.bytes ∧ HEq access.payload (realBytes format value) ∧
      (∀ i : Fin access.footprint.size,
        (environment.layout (access.footprint.byteAt i)).isSome=true) := by
  unfold wgmmaSharedRead at success
  cases answer : (readOracle oracle query >>= real format).mapError
      (fun _=>MachineFault.oracleType) with
  | error reason=>
    rw [answer] at success
    simp only [bind,Except.bind] at success
    cases success
  | ok result=>
    rw [answer] at success
    simp only [bind,Except.bind] at success
    let raw:=wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose) mn k
    let encoded : EncodedScalar:=⟨format.bytes,format.bytes_positive,realBytes format result⟩
    change (do
      let selected←makeMemoryAccess environment issuer .sharedCTA raw encoded
      pure (selected,result))=.ok (access,value) at success
    cases memory : makeMemoryAccess environment issuer .sharedCTA raw encoded with
    | error reason=>
      simp only [memory,bind,Except.bind] at success
      cases success
    | ok selected=>
      simp only [memory,bind,Except.bind,pure,Except.pure,Except.ok.injEq,
        Prod.mk.injEq] at success
      rcases success with ⟨sameAccess,sameValue⟩
      subst selected
      subst result
      obtain ⟨address,resolved,space,base,size,payload,_,_,_,_,allocated⟩:=
        makeMemoryAccess_sound environment issuer .sharedCTA raw encoded
          format.bytes access memory
      refine ⟨address,?_,space,base,size,payload,allocated⟩
      dsimp only [raw] at resolved
      rw [wgmma_operand_address_eq_row_phase] at resolved
      exact resolved

#print axioms wgmmaSharedRead_row_phase_binding
end MachineState

end PTX.Model
