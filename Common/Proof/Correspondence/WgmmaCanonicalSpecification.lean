import Common.Proof.Execution.Collectives.WgmmaPatternPhaseRules

namespace PTX.Model
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- One CuTe coordinate axis with two inner mixed-radix dimensions and
an unbounded outer coordinate. All strides here are in ELEMENTS. -/
structure WgmmaCuTeAxis where
  inner : Nat
  middle : Nat
  innerStride : Nat
  middleStride : Nat
  outerStride : Nat
  deriving DecidableEq, Repr

def WgmmaCuTeAxis.eval (axis : WgmmaCuTeAxis) (index : Nat) : Nat :=
  (index % axis.inner)*axis.innerStride +
    ((index/axis.inner)%axis.middle)*axis.middleStride +
    (index/(axis.inner*axis.middle))*axis.outerStride

/-- Literal coordinate/stride table from PTX9.4 section9.7.17.5.1.2.1.3.
The final outer dimensions called m/k in the ISA are not bounded here;
this evaluator covers every nonnegative coordinate. It specifies the
canonical pre-swizzle layout, not a second execution semantics. -/
def wgmmaISACanonicalAxes (element : WgmmaElementSize) (major : WgmmaMajor)
    (mode : Swizzle16Mode) (leadingElements strideElements : Nat) :
    WgmmaCuTeAxis × WgmmaCuTeAxis :=
  let t:=16/element.bytes
  match major,mode with
  | .mn,.none=>
      (⟨t,1,1,t,strideElements⟩,⟨8,1,t,0,leadingElements⟩)
  | .mn,.b32=>
      (⟨t,2,1,t,leadingElements⟩,⟨8,1,2*t,0,strideElements⟩)
  | .mn,.b64=>
      (⟨t,4,1,t,leadingElements⟩,⟨8,1,4*t,0,strideElements⟩)
  | .mn,.b128=>
      (⟨t,8,1,t,leadingElements⟩,⟨8,1,8*t,0,strideElements⟩)
  | .k,.none=>
      (⟨8,1,t,0,strideElements⟩,⟨t,1,1,0,leadingElements⟩)
  | .k,.b32=>
      (⟨8,1,2*t,0,strideElements⟩,⟨t,2,1,t,2*t⟩)
  | .k,.b64=>
      (⟨8,1,4*t,0,strideElements⟩,⟨t,2,1,t,2*t⟩)
  | .k,.b128=>
      (⟨8,1,8*t,0,strideElements⟩,⟨t,2,1,t,2*t⟩)

def wgmmaISACanonicalElementOffset (element : WgmmaElementSize) (major : WgmmaMajor)
    (mode : Swizzle16Mode) (leadingElements strideElements mn k : Nat) : Nat :=
  let axes:=wgmmaISACanonicalAxes element major mode leadingElements strideElements
  axes.1.eval mn + axes.2.eval k

/-- The implementation's BYTE offsets equal the literal CuTe coordinate
table in ELEMENT units, followed by one element-to-byte conversion.
No matrix bounds, chosen strides or base-zero premise are required. -/
theorem wgmma_canonical_byte_offset_eq_ISA
    (element : WgmmaElementSize) (major : WgmmaMajor) (mode : Swizzle16Mode)
    (leadingElements strideElements mn k : Nat) :
    wgmmaCanonicalByteOffset element major mode
      (leadingElements*element.bytes) (strideElements*element.bytes) mn k =
        wgmmaISACanonicalElementOffset element major mode
          leadingElements strideElements mn k * element.bytes := by
  cases element <;> cases major <;> cases mode <;>
    simp [wgmmaCanonicalByteOffset,wgmmaISACanonicalElementOffset,
      wgmmaISACanonicalAxes,WgmmaCuTeAxis.eval,WgmmaElementSize.bytes,
      Swizzle16Mode.widthBytes,Nat.add_mul,Nat.mul_assoc] <;> omega

/-- Descriptor offset fields are 16-byte units, regardless of the
multiplicand's element size. No overflow is hidden in this conversion. -/
theorem wgmma_descriptor_offset_byte_units (descriptor : WgmmaDescriptor) :
    descriptor.leadingBytes.toNat=descriptor.fields.leading.toNat*16 ∧
      descriptor.strideBytes.toNat=descriptor.fields.stride.toNat*16 := by
  have leadingBound:=descriptor.fields.leading.isLt
  have strideBound:=descriptor.fields.stride.isLt
  constructor <;>
    simp only [WgmmaDescriptor.leadingBytes,WgmmaDescriptor.strideBytes,
      descriptorDecodeBytes,BitVec.toNat_shiftLeft,BitVec.zeroExtend,
      BitVec.toNat_setWidth,Nat.shiftLeft_eq] <;> omega

/-- Actual decoded descriptors satisfy the byte/element correspondence
without requiring an extra Kernel Pre about divisibility or layout. -/
theorem wgmma_descriptor_canonical_offset_eq_ISA (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) (mn k : Nat) :
    wgmmaCanonicalByteOffset element major descriptor.fields.swizzle
      descriptor.leadingBytes.toNat descriptor.strideBytes.toNat mn k =
        wgmmaISACanonicalElementOffset element major descriptor.fields.swizzle
          (descriptor.fields.leading.toNat*(16/element.bytes))
          (descriptor.fields.stride.toNat*(16/element.bytes)) mn k * element.bytes := by
  obtain ⟨leadingBytes,strideBytes⟩:=wgmma_descriptor_offset_byte_units descriptor
  rw [leadingBytes,strideBytes]
  have leadingUnit :
      descriptor.fields.leading.toNat*(16/element.bytes)*element.bytes =
        descriptor.fields.leading.toNat*16 := by
    cases element <;> simp [WgmmaElementSize.bytes,Nat.mul_assoc]
  have strideUnit :
      descriptor.fields.stride.toNat*(16/element.bytes)*element.bytes =
        descriptor.fields.stride.toNat*16 := by
    cases element <;> simp [WgmmaElementSize.bytes,Nat.mul_assoc]
  simpa only [leadingUnit,strideUnit] using
    wgmma_canonical_byte_offset_eq_ISA element major descriptor.fields.swizzle
      (descriptor.fields.leading.toNat*(16/element.bytes))
      (descriptor.fields.stride.toNat*(16/element.bytes)) mn k

/-- The real descriptor address routine consumes the same literal
canonical layout and the existing full-field pattern permutation. -/
theorem wgmma_operand_address_eq_ISA_canonical (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) (mn k : Nat) :
    wgmmaOperandByteAddress descriptor element major mn k =
      wgmmaPatternPermutation descriptor.fields.swizzle
        (wgmmaEncodedPatternOrigin descriptor.fields.base)
        (descriptor.startBytes+BitVec.ofNat 64
          (wgmmaISACanonicalElementOffset element major descriptor.fields.swizzle
            (descriptor.fields.leading.toNat*(16/element.bytes))
            (descriptor.fields.stride.toNat*(16/element.bytes)) mn k * element.bytes)) := by
  dsimp only [wgmmaOperandByteAddress,wgmmaAddressFromOffset]
  rw [wgmma_descriptor_canonical_offset_eq_ISA]

#print axioms wgmma_canonical_byte_offset_eq_ISA
#print axioms wgmma_descriptor_offset_byte_units
#print axioms wgmma_descriptor_canonical_offset_eq_ISA
#print axioms wgmma_operand_address_eq_ISA_canonical
end PTX.Model
