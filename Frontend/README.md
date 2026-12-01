# Source frontend

The vendored parser and `vendor/tx_verify/Syntax.lean` preserve the PTX source syntax tree. Syntax.lean is unchanged from [mlc-ai/tx-verify](https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Core/Source/Syntax.lean), under Apache-2.0; `UPSTREAM.json` records hashes. `Lexical.lean` adapts that revision's literal and register utilities from Core/Source/Operand.lean into this project namespace and a separate literal datatype. All adaptations remain ordinary reducible Lean definitions.

`Tests/Frontend/Lexical.lean` checks literals and register declaration/width lookup by kernel reduction (`rfl`). Source preservation by the Python parser is an external translation obligation. These pieces do not yet decode a complete PTX entry, its instruction semantics, ABI, launch directives or scopes into the unified machine. The upstream ISA 9.5 grammar and assumption-based execution model are not imported. PTX ISA 9.4 remains this project's semantic reference; unsupported decoding will require explicit errors rather than a no-op or unmodeled fallback.

The full check audits Frontend theorem dependencies and validates unchanged vendored file hashes. Each concrete kernel continues to own its PTX, model and proofs.
