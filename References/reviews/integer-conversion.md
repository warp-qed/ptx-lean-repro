# Plain integer cvt: public integration review

Scope: the instruction-width result of unsaturated integer-to-integer cvt with
signed/unsigned 16-, 32- and 64-bit types, exact-width declared registers, and
explicit ordinary/immediate/special-register sources. Other physical-register
width conventions, byte forms, saturation, rounding modifiers and all floating
conversions are explicitly rejected by this decoder.

Normative source: pinned NVIDIA PTX ISA 9.4, §6.5.1 Table 15 and §9.7.10.24:
https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cvt

For a source integer bit vector x, the definition is:

- source signed: signExtend(destinationWidth, x);
- source unsigned: setWidth(destinationWidth, x).

Thus narrowing retains the low bits, while widening extends the source sign or
zero. Both type tags remain in IntegerConversion; destination signedness does
not change the plain instruction-width bit pattern. This must not be confused
with PTX's additional rules when a physical destination register is wider than
the instruction type. That case is outside the present decoder, not silently
approximated.

The shared ScalarOpcode.integerConvert is dispatched by the actual evalScalar.
It uses the same readMoveOperand as mov, checks the actual source width and
writes the converted bits at the actual destination width. A volatile %warpid
or %nwarpid read consumes the actual oracle sample and emits the actual
placementRead event; it is not replaced by an assumed geometric constant.
RegisterAccess includes its actual register read/write footprint.
RunEventRules proves event-prefix preservation with the same sampled event.
Foundation admission checks both supported integer widths; it neither changes
CandidateConstraints nor removes any of the original 22 fields.

Required dependency: the independently reconstructed paper ScalarMatmul uses
cvt.u64.u32 for the u64 row/stride calculations. Its ABI, matrix layouts and
loop invariants remain entirely in Kernels/ScalarMatmul.

Lean checks distinguish zero extension, truncation and negative-source sign
extension. Source checks distinguish the exact supported form from saturation,
rounding, floats, byte input and a larger physical destination. An actual
execution check verifies that volatile conversion retains query consumption
and event provenance.

This is a focused review of the connected conversion subset, not certification
of the full scalar ISA, source/target ABI, PTX UB-freedom or hardware correspondence.
