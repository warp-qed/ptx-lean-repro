# Bug0065Umul128

## 1. Kernel Overview

- **CUTLASS Bug ID**: `BUG-0065` (upstream CUTLASS Issue `#3492`, PR `#3520`)
- **Category**: `SM80 / numerical / integer_product`
- **Target Routine**: `cutlass::umul128` portable fallback (`include/cutlass/uint128.h`)
- **Bug Root Cause**: The pre-fix fallback computed `r_hi` by adding the low 32-bit halves (`& 0xffffffffULL`) of the cross-products `p_lh` and `p_hl` instead of their high 32-bit halves (`>> 32`), and omitted the carry `mid >> 32` from the middle sum. On `0xffffffff * 0x100000000`, it produces `hi = 0xffffffff` instead of `0`.
- **Fix Summary**: Compute `mid = (p_ll >> 32) + (p_lh & 0xffffffff) + (p_hl & 0xffffffff)`, assemble `lo = (p_ll & 0xffffffff) | (mid << 32)`, and assemble `hi = (p_lh >> 32) + p_hh + (p_hl >> 32) + (mid >> 32)`.

### 文件与目录导读

- [driver.cu](driver.cu): CUDA harness instantiating pre-PR `#3520` (`BUGGY_VERSION`) and post-PR `#3520` (`FIXED_VERSION`) `umul128` kernels, compiled with `nvcc -ptx -arch=sm_80 -O2`.
- [buggy.ptx](buggy.ptx), [fixed.ptx](fixed.ptx): Real `nvcc` SM80 PTX outputs (31 and 35 instructions).
- [export_kernel.py](export_kernel.py): Deterministic PTX-to-Lean module exporter (`--check` verified).
- [BuggyPtx.lean](BuggyPtx.lean), [FixedPtx.lean](FixedPtx.lean): Generated `Frontend` PTX AST modules.
- [Kernel.lean](Kernel.lean): `Params`, `Buffer`, 1-thread `LaunchGeometry`, `MemoryEnvironment`, `buggyProgram`, `fixedProgram`, `Pre`, `Post`, `pre_satisfiable`, and `observationDomain`.
- [SourceProof.lean](SourceProof.lean): Checked `Frontend` decoding and admission proofs (`buggy_source_launch_decoded`, `fixed_source_launch_decoded`).
- [BitVecProof.lean](BitVecProof.lean): Pure Lean 4 universal 128-bit multiplication theorem (`fixedUmul128_spec`) across all $2^{128}$ pairs $(a, b) \in \mathrm{BitVec}\ 64 \times \mathrm{BitVec}\ 64$ (tight to $2^{64} - 1$) and concrete counterexample (`buggyUmul128_counterexample`).
- [StepRules.lean](StepRules.lean): Per-instruction PTX machine-state transition rules.
- [TraceProof.lean](TraceProof.lean): Forward 35-step (`fixedProgram`) and 31-step (`buggyProgram`) trace lemmas and backward `Complete` trace extraction.
- [CorrectnessProof.lean](CorrectnessProof.lean): Universal functional correctness theorem `fixed_universal_correctness`.
- [WitnessProof.lean](WitnessProof.lean): Parameterized 22-constraint `CandidateConstraints` witness proving both `fixed_joint_nonvacuity` and `buggy_counterexample`.
- [Proof.lean](Proof.lean), [Certificate.lean](Certificate.lean): Top-level source-decoded certificates and `#print axioms` audit entry points.

## 2. Mathematical Specification

For arbitrary unsigned 64-bit integers $a, b \in \{0, \dots, 2^{64} - 1\}$, let $a = a_h \cdot 2^{32} + a_l$ and $b = b_h \cdot 2^{32} + b_l$ with $a_l, a_h, b_l, b_h < 2^{32}$. The exact 128-bit product satisfies:

$$\mathrm{hi} \cdot 2^{64} + \mathrm{lo} = a \cdot b, \qquad 0 \le \mathrm{lo}, \mathrm{hi} < 2^{64}.$$

The fixed decomposition attains the exact 64-bit maximum $\mathrm{hi} = 2^{64} - 1$ at $a = b = 2^{64} - 1$, leaving zero overflow slack in `r_hi`.

## 3. PTX Implementation

Compiled directly with `/usr/local/cuda-13.2/bin/nvcc -ptx -arch=sm_80 -O2`:
- `buggy.ptx`: 31 PTX instructions (4 `.param` loads, 4 `cvta.to.global.u64`, 2 `ld.global.u64`, 18 64-bit integer arithmetic/shift/bitops, 2 `st.global.u64`, `ret`).
- `fixed.ptx`: 35 PTX instructions (4 `.param` loads, 4 `cvta.to.global.u64`, 2 `ld.global.u64`, 22 64-bit integer arithmetic/shift/bitops, 2 `st.global.u64`, `ret`).
- **Frontend admission workarounds required**: `driver.cu` uses 1-argument `__launch_bounds__(1)` (to avoid `.minnctapersm`, which `Frontend/LaunchDirectives.lean` rejects) and an empty `asm("" : "+l"(mid_hi))` optimization barrier (to prevent NVVM from fusing `shl.b64` + `or.b64` into `bfi.b64`, which PTX-Lean does not admit).

## 4. Launch and Memory Layout

- Launch geometry: `gridDim = (1, 1, 1)`, `blockDim = (1, 1, 1)`, `clusterDim = (1, 1, 1)` (1 thread `thread0`).
- Global allocations: 4 pairwise disjoint, 8-byte aligned, non-wrapping 8-byte buffers (`inA` = alloc 0, `inB` = alloc 1, `outLo` = alloc 2, `outHi` = alloc 3) plus 32-byte `.kernelParam` allocation (alloc 4).
- Global observation domain covers all 32 global bytes across `inA`, `inB`, `outLo`, `outHi`.

## 5. Preconditions

`Pre p initial a b` requires:
1. Non-wrap: `p.base buf + 8 ≤ 2^64` for all 4 buffers.
2. Alignment: `p.base buf % 8 = 0` for all 4 buffers.
3. Pairwise disjointness across the 4 global buffers.
4. Entry parameter bytes match the 4 base pointers `parameterPointer p slot`.
5. Global input bytes encode `a` in alloc 0 and `b` in alloc 1 (`integerBytes 8`); all other bytes in `initial` are universally quantified.

## 6. Postconditions

`Post a b final` requires existence of `lo hi : Word64` such that:
- `hi.toNat * 2^64 + lo.toNat = a.toNat * b.toNat`,
- `final ⟨2, i⟩ = integerBytes 8 lo i` for all `i : Fin 8`,
- `final ⟨3, i⟩ = integerBytes 8 hi i` for all `i : Fin 8`.

## 7. Functional Correctness Proof

### 7.1 Execution Trace

`fixed_run_backward` and `fixed_complete_events` in [TraceProof.lean](TraceProof.lean) extract the exact 10-event trace (`threadStart`, 4 parameter loads, 2 global loads returning oracle words `va, vb`, 2 global stores of `fixedUmul128 va vb`, and `threadExit`) from any `Complete` execution of `fixedKernel`.

### 7.2 Event Structure

`fixed_writes_cases` in [CorrectnessProof.lean](CorrectnessProof.lean) proves that the only write events in any consistent complete execution are the two 8-byte stores to `outLo` (alloc 2) and `outHi` (alloc 3).

### 7.3 Relation Reasoning

`fixed_write_cause_to_observer` lifts `po` (`33/34 < 35`) composed with `completionSW` (`threadExit → kernelEnd → observer`) into `wgmmaAwareCause`. `fixed_no_dataRace` proves complete race freedom (and thus `noMixedSizeRace`) using `hc.programPoints` for uniqueness of the single-thread stores.

### 7.4 Oracle Reasoning

`fixed_input_eq` applies `ByteGraph.observer_value_of_no_write` to the unwritten input allocations `0` and `1` and uses `integerBytes_injective 8` to conclude `va = a` and `vb = b`.

### 7.5 Computational Correctness

`fixedUmul128_spec` in [BitVecProof.lean](BitVecProof.lean) proves `(fixedUmul128 a b).2.toNat * 2^64 + (fixedUmul128 a b).1.toNat = a.toNat * b.toNat` directly via bitvector/natural-number algebra (without `bv_decide` or `native_decide`) so the axiom set remains pure.

### 7.6 Observer Reasoning

`fixed_universal_correctness` applies `ByteGraph.observer_value_of_latest` and `ObservedExecution.observe_allocated` to prove `e.observe` matches `fixedUmul128 a b` on all 16 output bytes.

## 8. Non-vacuity Proof

`WitnessSetup.candidate_constraints` in [WitnessProof.lean](WitnessProof.lean) constructs an explicit 44-event `ObservedExecution` and `ConsistencyWitness` discharging all 22 `CandidateConstraints` (reusing `ExecutionGraph.PlainEvents.*`), instantiated both for `fixed_joint_nonvacuity` (universally over all `Pre` inputs and `MachineProfile`s) and `buggy_counterexample` (on `0xffffffff * 0x100000000`).

## 9. Satisfiability of Preconditions

`pre_satisfiable` in [Kernel.lean](Kernel.lean) witnesses `Pre demoParams (initialFor demoParams a b ...) a b` for arbitrary `a b : Word64` at aligned disjoint addresses `0x1000..0x4000`.

## 10. Validation Results

- **Certificates exported & audited (`#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`)**:
  - `buggy_counterexample`
  - `fixed_universal_correctness`
  - `fixed_joint_nonvacuity`
  - `pre_satisfiable`
  - `source_buggy_counterexample`
  - `source_fixed_certificate`
- **Measured Build Timings (incremental `lake build`, `LEAN_NUM_THREADS=8`, `-j2`)**:
  - PTX generation + frontend admission diagnosis (`bfi.b64` & `.minnctapersm`) + `export_kernel.py`: ~94s wall-clock
  - `BitVecProof.lean`: `6.5s`
  - `StepRules.lean`: `6.1s`
  - `TraceProof.lean`: `35.8s` (dominated by 35-step nested `MachineState.write` reduction)
  - `CorrectnessProof.lean`: `6.3s`
  - `WitnessProof.lean`: `10.0s`

## 11. Assumptions and Limitations

- **Frontend ISA gaps exposed**: `nvcc` naturally lowers `(p_ll & 0xffffffffULL) | (mid << 32)` to `bfi.b64` even at `-O1`, and `__launch_bounds__(1, 1)` to `.minnctapersm 1`; neither is admitted by PTX-Lean's frontend, requiring minimal source-level workarounds (`asm("" : "+l"(mid_hi))` and 1-arg `__launch_bounds__(1)`).
- **Proof-to-kernel ratio**: Even for a 1-thread, 35-instruction pure-integer kernel with zero synchronization, full PTX-Lean verification requires ~2,100 lines of Lean across 10 proof files due to 22-constraint non-vacuity boilerplate, manual per-instruction step rules, and pure-axiom bitvector reasoning (since `bv_decide` introduces `Lean.ofReduceBool`).
