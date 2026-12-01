# Source frontend

The vendored parser and `vendor/tx_verify/Syntax.lean` preserve the PTX source syntax tree. Syntax.lean is unchanged from [mlc-ai/tx-verify](https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Core/Source/Syntax.lean), under Apache-2.0; `UPSTREAM.json` records hashes. `Lexical.lean` adapts that revision's literal and register utilities from Core/Source/Operand.lean into this project namespace and a separate literal datatype. All adaptations remain ordinary reducible Lean definitions.

`Tests/Frontend/Lexical.lean` checks literals and register declaration/width lookup by kernel reduction (`rfl`). Source preservation by the Python parser is an external translation obligation. These pieces do not yet decode a complete PTX entry, its instruction semantics, ABI, launch directives or scopes into the unified machine. The upstream ISA 9.5 grammar and assumption-based execution model are not imported. PTX ISA 9.4 remains this project's semantic reference; unsupported decoding will require explicit errors rather than a no-op or unmodeled fallback.

The full check audits Frontend theorem dependencies and validates unchanged vendored file hashes. Each concrete kernel continues to own its PTX, model and proofs.


Operands.lean resolves declared bit/predicate registers (including unprefixed source symbols), signed 32-bit address displacements and explicit launch/ABI address relocations. Relocation values must fit their declared 32/64-bit width. They contain addresses, never expected memory outputs. Ambiguous or unresolved names and unsupported address shapes are errors. The full ABI still must validate the environment it supplies.

Async.lean decodes the implemented cp.async ca/cg shared/global forms, full/partial/ignored sources, source predication, ordinary and bulk group controls, and cp.async.mbarrier.arrive with reservation/noinc. Group controls retain distinct families and read/full completion. Unsupported opcode/modifier/operand combinations fail explicitly. This is a partial source instruction decoder, not a complete PTX entry admission procedure: cache/prefetch variants, full entry scope/ABI and target/version checks remain open.

Tests/Frontend/Async.lean checks 37 preservation/rejection properties by Lean kernel reduction and links a decoded copy to the common backend's actual issue/read/write event theorem. These checks do not establish source-program consistency, a complete rf/co witness, or kernel migration.


Bulk.lean extends the copy-family dispatcher with the four implemented linear bulk routes and incoming .tile/cta_group::1 2D TMA. Linear bulk decoding retains weak/relaxed semantics, scope, .b128 element type for strong operations, the actual mbarrier/group mechanism and optional 64-bit cache policy. Tensor decoding retains descriptor/coordinate operands, destination/barrier state space and optional cache policy. Multicast, report-on, ignore_oob, masks, alternate tensor ranks/modes, tensor stores and unsupported qualifiers remain explicit errors. Full entry ABI and target/version validation are unfinished, so this partial decoder is not a final program admission API.

Tests/Frontend/Bulk.lean contains 35 component proofs. One uses the same tma2DEvents builder as the actual TMA backend to connect decoded source to distinct descriptor-group and data-complete-tx records. The public event builder proves the emitted completion's byte count and release.cluster asynchronous origin. It does not assert completion merely because an event is listed: candidate mbarrier history and publication rules still must validate the event.


export_source.py reuses the pinned tx-verify source serializer and unchanged lean_wrap.py. Its adaptations use this project's syntax import, numeric generated definition names (PTX function names remain string data), a checked Lean namespace, Unicode-preserving strings and exact UTF-8 source bytes including CRLF in the source hash. The original and adapted file hashes are recorded in vendor/tx_verify/UPSTREAM.json. This remains an external Python translation step.

Each existing kernel now owns Ptx.lean beside kernel.ptx, Kernel.lean and Proof.lean. The shared source audit regenerates and compares each present source tree; the default Kernels library builds them. Existing model/proof files are unchanged by adding an AST. Regenerate with:

```bash
bash scripts/run.sh python -I Frontend/export_source.py Kernels/TwoThreadAdd/kernel.ptx -o Kernels/TwoThreadAdd/Ptx.lean --namespace Kernels.TwoThreadAdd.Source
```

Add --check to compare without writing. Frontend/test_source_export.py runs seven preservation, chunking, escaping and explicit-rejection tests, including four generated Lean compilation fixtures. Passing them is not a verified-parser theorem or a kernel migration.
