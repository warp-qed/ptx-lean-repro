# Source frontend

## Source-to-launch construction

[Launch.lean](Launch.lean) connects the checked module to an actual common `KernelLaunch`. It checks structural geometry, `.reqntid` dimensions, `.maxntid` total threads and the connected generic/global/parameter address-width profile. Runtime `.ptr` attributes are explicitly rejected until their pointer-space/alignment validation is implemented. State-specific shared/local widths are retained. No Oracle or expected output is supplied to this constructor.

All ten current entries have exact launch-identity proofs in their own `SourceLaunchProof.lean`. TwoThreadAdd and SimpleMegakernel additionally combine successful source construction with their original-Pre universal correctness, joint non-vacuity and Pre satisfiability. This reuses their existing mathematical proofs; it adds no kernel migration and does not repair the Hopper Post obstruction. Physical hardware limits and full runtime storage/ABI correspondence remain separate. See [the checked evidence](../References/source-launch-construction-check.json).

## Current checked module boundary

`decodeSingleEntryModule` in [Module.lean](Module.lean) is the checked boundary for the connected single flat-entry scope. It retains the parsed header and ABI metadata, verifies declared version/target features, resolves actual parameter address placement, preserves `.reqntid`/`.maxntid`, decodes the body and carries the actual `checkFoundationProgram` proof. Unsupported forms return errors. `.maxntid` bounds the total block thread count; `.reqntid` fixes the dimensions exactly.

All ten current source entries have per-kernel `ModuleAdmissionProof.lean` proofs of the same decoded program and source launch compatibility; Hopper remains a source-admitted entry with a proved current-model Post counterexample. Nine correctness certificates and the actual MoE sequence certificate are unchanged. See [the checked scope and evidence](../References/source-module-admission-check.json).

This is not full PTX source/ABI certification: the connected pass starts at PTX6.0/sm70, accepts one flat entry with the represented storage forms and launch attributes, and rejects other source constructs explicitly. Runtime pointer attributes, allocation/geometry/hardware limits, external Python-parser fidelity and author-code correspondence remain separate obligations. Existing `decodeFlatEntryBody` is the internal body decoder, not an alternative module-validation API. The earlier component notes below describe their original partial scope.

The vendored parser and `vendor/tx_verify/Syntax.lean` preserve the PTX source syntax tree. Syntax.lean is unchanged from [mlc-ai/tx-verify](https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Core/Source/Syntax.lean), under Apache-2.0; `UPSTREAM.json` records hashes. `Lexical.lean` adapts that revision's literal and register utilities from Core/Source/Operand.lean into this project namespace and a separate literal datatype. All adaptations remain ordinary reducible Lean definitions.

`Tests/Frontend/Lexical.lean` checks literals and register declaration/width lookup by kernel reduction (`rfl`). Source preservation by the Python parser is an external translation obligation. The current flat-entry decoder connects the admitted instruction forms to the unified machine; complete module/target/ABI and launch-directive validation outside the checked scope above remains unfinished. The upstream ISA 9.5 grammar and assumption-based execution model are not imported. PTX ISA 9.4 remains this project's semantic reference; unsupported decoding will require explicit errors rather than a no-op or unmodeled fallback.

The full check audits Frontend theorem dependencies and validates unchanged vendored file hashes. Each concrete kernel continues to own its PTX, model and proofs.


Operands.lean resolves declared bit/predicate registers (including unprefixed source symbols), signed 32-bit address displacements and explicit launch/ABI address relocations. Relocation values must fit their declared 32/64-bit width. They contain addresses, never expected memory outputs. Ambiguous or unresolved names and unsupported address shapes are errors. The full ABI still must validate the environment it supplies.

Async.lean decodes the implemented cp.async ca/cg shared/global forms, full/partial/ignored sources, source predication, ordinary and bulk group controls, and cp.async.mbarrier.arrive with reservation/noinc. Group controls retain distinct families and read/full completion. Unsupported opcode/modifier/operand combinations fail explicitly. This is a partial source instruction decoder, not a complete PTX entry admission procedure: cache/prefetch variants, full entry scope/ABI and target/version checks remain open.

Tests/Frontend/Async.lean checks 37 preservation/rejection properties by Lean kernel reduction and links a decoded copy to the common backend's actual issue/read/write event theorem. These checks do not establish source-program consistency, a complete rf/co witness, or kernel migration.


Bulk.lean extends the copy-family dispatcher with the four implemented linear bulk routes and incoming .tile/cta_group::1 2D TMA. Linear bulk decoding retains weak/relaxed semantics, scope, .b128 element type for strong operations, the actual mbarrier/group mechanism and optional 64-bit cache policy. Tensor decoding retains descriptor/coordinate operands, destination/barrier state space and optional cache policy. Multicast, report-on, ignore_oob, masks, alternate tensor ranks/modes, tensor stores and unsupported qualifiers remain explicit errors. Full entry ABI and target/version validation are unfinished, so this partial decoder is not a final program admission API.

Tests/Frontend/Bulk.lean contains 35 component proofs. One uses the same tma2DEvents builder as the actual TMA backend to connect decoded source to distinct descriptor-group and data-complete-tx records. The public event builder proves the emitted completion's byte count and release.cluster asynchronous origin. It does not assert completion merely because an event is listed: candidate mbarrier history and publication rules still must validate the event.


export_source.py reuses the pinned tx-verify source serializer and unchanged lean_wrap.py. Its adaptations use this project's syntax import, numeric generated definition names (PTX function names remain string data), a checked Lean namespace, Unicode-preserving strings and exact UTF-8 source bytes including CRLF in the source hash. The original and adapted file hashes are recorded in vendor/tx_verify/UPSTREAM.json. This remains an external Python translation step.

Each existing kernel now owns Ptx.lean beside kernel.ptx, Kernel.lean and Proof.lean. The shared source audit regenerates and compares each present source tree; the default Kernels library builds them. Actual source-to-program decoding is proved in each kernel directory; an exported AST alone is not that proof. Regenerate with:

```bash
bash scripts/run.sh python -I Frontend/export_source.py Kernels/TwoThreadAdd/kernel.ptx -o Kernels/TwoThreadAdd/Ptx.lean --namespace Kernels.TwoThreadAdd.Source
```

Add --check to compare without writing. Frontend/test_source_export.py runs the current preservation, chunking, escaping, explicit-rejection and decoder/admission fixtures, compiling generated Lean sources. Passing them is not a verified-parser theorem or a kernel migration.


Scalar.lean and Memory.lean add partial entry-instruction decoding for typed mov/integer arithmetic/products/setp/branches, ordinary scalar ld/st and scalar atom. Special-register reads remain common special operands (volatile warpid samples are not folded to tid). Branch labels are resolved from an explicit source-derived label table; the complete table-building/scoping pass is unfinished. The entry-only ret decoder must not be used for device functions. Memory decoding retains state space, weak/volatile/strong semantics and scope; atom retains old-value destination/sink, CAS compare/replacement and noftz. Red is explicitly rejected, rather than silently emitted as an atom with a sink.

The actual runtime still validates resolved memory spaces: source generic qualifiers do not establish where an address points. Floating literals/conversions/arithmetic, widened-register forms, vectors, remaining instructions, module ABI/scopes and target/version admission are unfinished. Tests/Frontend/Scalar.lean and Memory.lean contain 56 preservation/rejection checks. These partial decoders are not full source-program admission or kernel migration.


Entry.lean indexes flat entry-body register declarations and source labels, then decodes the instruction list with one shared register environment and label table. checkedDecodedProgram requires a Lean proof of successful decoding; no error path supplies a default empty program. Device functions, duplicate labels/registers, nested scopes, storage declarations and entry directives outside this implemented pass are rejected. This is body decoding only. The symbol table is still an input whose complete ABI derivation/validation must be implemented, and header target/version/launch validation remains separate. Tests/Frontend/Entry.lean adds 11 checks. Isolated checks also decode the two existing preserved kernel source trees into 13/15 common instructions, without claiming ABI admission or proof migration.

CTABarrier.lean decodes verified full-CTA sync spellings and preserves the aligned flag and u32 resource. Named-count/arrive/reduction and unsupported forms fail explicitly; the same public entry dispatcher and whole-program admission are checked. Generation readiness and same-invocation return pairing are enforced by the unified component constraints, not by the parser. Targeted integration and full isolated regression passed.

full-CTA sync 同次调用代次约束与统一准入于 2026-12-02T22:00:21.723851+00:00 通过完整隔离回归。4 个已迁移 Kernel 的全称正确性、逐 Pre 同图非空洞性及 Pre 可满足性全部重新检查通过；完整论文模型仍未完成。

论文 FlashAttention 所需的普通 f32/f64 二元算术、显式舍入 div 和 ex2.approx.f32 已接通公共前端与统一准入，沿用既有精确实数后台；完整回归于 2026-12-02T23:24:53.138750+00:00 通过。未接通修饰符显式拒绝，未改变内存保护条件、参数绑定或异步语义。FlashAttention 已在固定入口参数版本完成全称 Post、逐 Pre 联合见证与 Pre 可满足性；全项目回归与完整语义认证仍需单独检查。

标量实数扩展于 2026-12-02T23:24:53.138750+00:00 通过完整隔离回归。原有4个闭环 Kernel 及 Ampere 的既有源码/Pre/参数前缀阶段均重新检查通过。全部22项同图约束、全局混合尺寸竞争保护、参数规则和异步实现保持不变；完整论文模型及其他应用仍未完成。
