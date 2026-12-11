# Bug0024RmsNormOffset

## 1. Kernel Overview

- **CUTLASS Bug ID**: `BUG-0024` (upstream CUTLASS PR `#3926`)
- **Category**: `SM100 / memory / index_overflow`
- **Target Routine**: `blackwell_rmsnorm` / multi-CTA RMSNorm pointer-offset calculation
- **Bug Root Cause**: Computing `int offset = bidx * rows_per_block * N` in 32-bit integer arithmetic (`mul.lo.s32` twice before widening to `u64`) wraps modulo $2^{32}$ when `rows_per_block * N ≥ 2^32`. On `rows_per_block = 2, N = 0x80000000`, CTA `1` computes offset `0` instead of `2^32`, silently aliasing CTA `0`'s input and output buffers and leaving CTA `1`'s output buffer unwritten.
- **Fix Summary**: Widen `bidx * rows_per_block` to 64-bit (`mul.wide.u32`) and multiply by 64-bit `N` (`mul.lo.s64`) before scaling by `sizeof(float)` (`shl.b64 ..., 2`).

### 文件与目录导读

- [driver.cu](driver.cu): Multi-CTA (`gridDim=(2,1,1), blockDim=(2,1,1)`) CUDA warp-reduced RMSNorm harness comparing pre-PR `#3926` (`BUGGY_VERSION`) and post-PR `#3926` (`FIXED_VERSION`), compiled with `nvcc -ptx -arch=sm_90a -O2`.
- [buggy.ptx](buggy.ptx), [fixed.ptx](fixed.ptx): Real `nvcc` SM90a PTX outputs (30 and 29 instructions).
- [export_kernel.py](export_kernel.py): Deterministic PTX-to-Lean exporter (`--check` verified).
- [BuggyPtx.lean](BuggyPtx.lean), [FixedPtx.lean](FixedPtx.lean): Generated `Frontend` PTX AST modules.
- [Kernel.lean](Kernel.lean): `Cta := Fin 2`, `Lane := Fin 2`, `Params`, `overflowParams` (`rowsPerBlock = 2, N = 0x80000000`, 16 GiB virtual stride), `MemoryEnvironment`, `Pre`, `Post`, `pre_satisfiable`, and `observationDomain`.
- [SourceProof.lean](SourceProof.lean): Checked `Frontend` decoding and admission proofs (`buggy_source_launch_decoded`, `fixed_source_launch_decoded`).
- [StepRules.lean](StepRules.lean): Per-instruction PTX machine-state step rules (including `ld.param.u32` into `.b64`, `mul.wide.u32`, `mul.lo.s64`, `shfl.sync.bfly.b32`, `fma.rn.f32`, `rsqrt.approx.f32`) plus 64-bit universal offset theorem (`fixed_byte_addr_eq`) and 32-bit wrap-around aliasing theorem (`buggy_overflow_addr_eq`).
- [TraceProof.lean](TraceProof.lean): Projection-only `MachineState` unwinding (`fixed_run_forward_gen`, `fixed_run_forward`, `buggy_overflow_run_forward`) and backward `Complete` trace extraction (`fixed_run_backward`) handling polymorphic `shfl.sync` / `mov.b32` float/zero-bits promotion.
- [CorrectnessProof.lean](CorrectnessProof.lean): Multi-CTA warp-shuffle alignment and universal functional correctness theorem `fixed_universal_correctness`.
- [WitnessBase.lean](WitnessBase.lean): `SimpleEvents` protocol-discharge helper (allowing `.shuffle` alongside ordinary memory/boundary events).
- [WitnessProof.lean](WitnessProof.lean): Unified 70-event `WitnessSetup` proving both `fixed_joint_nonvacuity` and `buggy_counterexample` (including weak write-write race coherence handling on aliased CTA 0 output).
- [Proof.lean](Proof.lean), [Certificate.lean](Certificate.lean): Top-level source-decoded certificates and `#print axioms` audit entry points.

## 2. Mathematical Specification

For each CTA $b \in \{0, 1\}$ and lane $l \in \{0, 1\}$, given real inputs $x_{b, 0}, x_{b, 1} \in \mathbb{R}$, the warp-reduced RMSNorm specification with $\varepsilon = 1$ is:

$$\mathrm{rmsNormVal}(x_{b, 0}, x_{b, 1}, x_{b, l}) = x_{b, l} \cdot \left(\sqrt{\tfrac{1}{2}(x_{b, 0}^2 + x_{b, 1}^2) + 1}\right)^{-1}.$$

With `stride = rowsPerBlock * N`, CTA `b`'s input and output live at `xPtr + 4 * b * stride` and `outPtr + 4 * b * stride` respectively, even when `stride ≥ 2^32` (modeled directly at `stride = 2^32`, 16 GiB virtual gap, with only 32 observed global bytes).

## 3. PTX Implementation

Compiled directly with `/usr/local/cuda-13.2/bin/nvcc -ptx -arch=sm_90a -O2`:
- `buggy.ptx`: 30 PTX instructions (4 `.param` loads, `mul.lo.s32` twice, `cvt.u64.u32`, `ld.global.f32`, `mul.f32`, `mov.b32`, `shfl.sync.bfly.b32`, `add.f32`, `fma.rn.f32`, `rsqrt.approx.f32`, `st.global.f32`, `ret`).
- `fixed.ptx`: 29 PTX instructions (uses `ld.param.u32 %rd3` zero-extending load, `mul.wide.u32`, and `mul.lo.s64` to compute the full 64-bit CTA offset without 32-bit wrap-around).
- **Frontend admission note**: Removing `__restrict__` on `const float* x` prevents `nvcc` from emitting `ld.global.nc.f32` (non-coherent load, outside the admitted PTX-Lean fragment).

## 4. Launch and Memory Layout

- Launch geometry: `gridDim = (2, 1, 1)`, `blockDim = (2, 1, 1)`, `clusterDim = (1, 1, 1)` (4 threads across 2 CTAs, 1 two-lane warp per CTA).
- Global allocations: 4 pairwise disjoint, 4-byte aligned, non-wrapping 8-byte global buffers (`in0` = alloc 0 at `xPtr`, `in1` = alloc 1 at `xPtr + 4*stride`, `out0` = alloc 2 at `outPtr`, `out1` = alloc 3 at `outPtr + 4*stride`) plus 24-byte `.kernelParam` allocation (alloc 4).
- Global observation domain covers all 32 global bytes across `in0`, `in1`, `out0`, `out1`.

## 5. Preconditions

`Pre p initial x` requires:
1. `2 ≤ p.stride`, non-wrap `p.base buf + 8 ≤ 2^64`, and `4 * (p.stride + 2) ≤ 2^64`.
2. 4-byte alignment `p.base buf % 4 = 0` and pairwise disjointness across the 4 buffers.
3. Entry parameter bytes match `(xPtr, outPtr, rowsPerBlock, N)`.
4. Input bytes in alloc `b` (`b ∈ {0, 1}`) encode `realBytes .f32 (x b l) i`; all other bytes in `initial` are universally quantified.

## 6. Postconditions

`Post x final` requires that for every CTA `b : Cta`, lane `l : Lane`, and byte `i : Fin 4`:
- `final ⟨2 + b.val, 4 * l.val + i.val⟩ = realBytes .f32 (rmsNormVal (x b 0) (x b 1) (x b l)) i`.

## 7. Functional Correctness Proof

### 7.1 Execution Trace

`fixed_run_backward` in [TraceProof.lean](TraceProof.lean) extracts the exact 9-event per-thread trace for all 4 threads (`(b, l) : Cta × Lane`), using projection-only `MachineState` rewrite lemmas to avoid exponential record-update blowup across 29 straight-line instructions, and a 2-step fault-forward argument (`mov.b32` + `add.f32`) to classify the polymorphic `shfl.sync.bfly.b32` oracle result (`MachineState.real .f32 outScalar = .ok partnerSq`).

### 7.2 Event Structure

`fixed_writes_cases` and `fixed_reads_cases` in [CorrectnessProof.lean](CorrectnessProof.lean) classify all memory writes (4 disjoint 4-byte stores by `(b, l)` to `Buffer.outFor b`) and all reads (parameter loads, input loads, and global observers).

### 7.3 Relation Reasoning

`fixed_write_cause_to_observer` establishes `wgmmaAwareCause` from each thread's store to every matching observer via `po` (`28 < 29`) + `completionSW` (`threadExit → kernelEnd → observer`). `fixed_no_dataRace` proves complete race freedom across both CTAs.

### 7.4 Oracle Reasoning

`fixed_input_eq` applies `ByteGraph.observer_value_of_no_write` and `represented_real_unique` to prove `val b l = x b l` for all 4 threads. `fixed_shuffle_partner_eq` aligns the single shuffle generation within each CTA via `ShuffleRules.ready` and applies `ShuffleRules.value` to prove `partnerSq b l = (x b (otherLane l))^2` (ruling out any `.bits 32 0` mismatch).

### 7.5 Computational Correctness

`fixed_byte_addr_eq` in [StepRules.lean](StepRules.lean) proves the 64-bit `mul.wide.u32` + `mul.lo.s64` + `shl.b64 2` address equals `base + b * (4 * stride) + 4 * l` without overflow; `threadOutput_eq_rmsNorm` in [CorrectnessProof.lean](CorrectnessProof.lean) proves symmetry `x_1^2 + x_0^2 = x_0^2 + x_1^2` and matches `rmsNormVal`.

### 7.6 Observer Reasoning

`fixed_universal_correctness` applies `ByteGraph.observer_value_of_latest` and `ObservedExecution.observe_allocated` to prove `Post x e.observe`.

## 8. Non-vacuity Proof

`WitnessSetup.candidate_constraints` in [WitnessProof.lean](WitnessProof.lean) constructs an explicit 70-event `ObservedExecution` and `ConsistencyWitness` (1 `kernelStart` + 4×9 thread events + 1 `kernelEnd` + 32 observers) discharging all 22 `CandidateConstraints`, including `ShuffleRules` and weak-store coherence, instantiated for both `fixed_joint_nonvacuity` and `buggy_counterexample`.

## 9. Satisfiability of Preconditions

`pre_satisfiable` in [Kernel.lean](Kernel.lean) witnesses `Pre overflowParams (initialFor overflowParams x ...) x` with `rowsPerBlock = 2, N = 0x80000000` (`stride = 2^32`, 16 GiB virtual offset between CTA 0 and CTA 1).

## 10. Validation Results

- **Certificates exported & audited (`#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`)**:
  - `buggy_counterexample`
  - `fixed_universal_correctness`
  - `fixed_joint_nonvacuity`
  - `pre_satisfiable`
  - `source_buggy_counterexample`
  - `source_fixed_certificate`
- **Incremental build timings (warm `.lake/build/`, `LEAN_NUM_THREADS=8`, `-j2`)**:
  - `SourceProof.lean`: `36.6s`
  - `StepRules.lean`: `7.9s`
  - `TraceProof.lean`: `6.5s` (reduced from `54.8s` `whnf` timeout via projection-only `MachineState` lemmas)
  - `CorrectnessProof.lean`: `5.5s`
  - `WitnessBase.lean`: `6.3s`
  - `WitnessProof.lean`: `~21s` (incremental)
- **Commands verified**:
  - `.venv/bin/python cutlass/Bug0024RmsNormOffset/export_kernel.py --check`
  - `bash scripts/run.sh lake build cutlass.Bug0024RmsNormOffset.Certificate`

## 11. Scope and Limitations

- Models a 2-CTA × 2-lane warp-reduced RMSNorm slice with real-valued floating-point semantics (`FloatFormat.f32`) matching PTX-Lean's exact real arithmetic model rather than IEEE-754 ULP rounding.
- Exercises the exact 32-bit `mul.lo.s32` wrap-around defect and 64-bit `mul.wide.u32` + `mul.lo.s64` fix at a true 16 GiB (`stride = 2^32`) virtual offset.
