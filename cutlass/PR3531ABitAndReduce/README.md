# PR3531ABitAndReduce

## 1. Kernel Overview

- **CUTLASS Bug ID**: `PR-3531-a` (upstream CUTLASS PR `#3531`)
- **Category**: `SM80 / computation / sub_byte_reduction`
- **Target Routine**: `ReduceArrayOperation<logical_and<uint1b_t>, uint1b_t, N>` (`include/cutlass/array_subbyte.h`)
- **Bug Root Cause**: Pre-PR `#3531`, the packed 1-bit (`uint1b_t`) logical-AND array reduction iterated over all full bytes (`0 .. N/8 - 1`) and tested `b != 0` instead of `b == 0xFFu` (and similarly failed to check all `N % 8` valid bits in the partial tail byte against the bitmask `(1u << (N % 8)) - 1`). As a result, any packed byte with at least one `1` bit (e.g., `0x01`, where bit 0 is `1` and bits `1..7` are `0`) falsely reports that all bits are `1`.
- **Fix Summary**: Check `b == 0xFFu` across every full byte `0 .. N/8 - 1`, and if `N % 8 != 0`, check `(tail & ~((-1u) << (N % 8))) == ~((-1u) << (N % 8))` on byte `N/8`, writing `1` iff every bit `0 .. N - 1` is `1`.

### 文件与目录导读

- [driver.cu](driver.cu): CUDA harness instantiating pre-PR `#3531` (`BUGGY_VERSION`) and post-PR `#3531` (`FIXED_VERSION`) packed 1-bit AND reductions with unbounded runtime bit count `N` (`#pragma unroll 1`), compiled with `/usr/local/cuda/bin/nvcc -ptx -arch=sm_80 -O2`.
- [buggy.ptx](buggy.ptx), [fixed.ptx](fixed.ptx): Real `nvcc` SM80 PTX outputs (23 and 33 instructions; `.pragma "nounroll";` stripped for PTX-Lean frontend admission).
- [export_kernel.py](export_kernel.py): Deterministic PTX-to-Lean module exporter (`--check` verified).
- [BuggyPtx.lean](BuggyPtx.lean), [FixedPtx.lean](FixedPtx.lean): Generated `Frontend` PTX AST modules.
- [Kernel.lean](Kernel.lean): `Params`, 1-thread `LaunchGeometry`, `MemoryEnvironment`, `buggyProgram`, `fixedProgram`, `Pre`, `Post`, `pre_satisfiable`, and `observationDomain`.
- [SourceProof.lean](SourceProof.lean): Checked `Frontend` decoding and admission proofs (`buggy_source_launch_decoded`, `fixed_source_launch_decoded`).
- [BitVecProof.lean](BitVecProof.lean): Pure Lean 4 sub-byte bit-to-byte correspondence (`fixedResultBool_eq_allBitsSet`), proving equality between byte-level `0xFF` + dynamic tail-mask checks and bit-level `∀ i < N, bit i = 1` without `bv_decide`.
- [StepRules.lean](StepRules.lean): Per-instruction PTX transition rules covering `ld.global.u8` (into both 16-bit and 32-bit registers), `setp.eq.s16`, `shl.b32`, `not.b32`, `and.b32`, dynamic loop branches, and `st.global.u8`.
- [TraceProof.lean](TraceProof.lean): Symbolic loop-invariant induction for arbitrary runtime `N` (`fixed_run_forward`, `fixed_run_backward`) and 23-step buggy counterexample trace (`buggy_demo_forward`).
- [CorrectnessProof.lean](CorrectnessProof.lean): Universal functional correctness theorem `fixed_universal_correctness` over arbitrary runtime `N ≥ 1` (`N + 7 < 2^32`).
- [WitnessProof.lean](WitnessProof.lean): Parametric `O(N/8)`-event 22-constraint `CandidateConstraints` witness (`WitnessSetup`) proving both `fixed_joint_nonvacuity` (for arbitrary runtime `N`) and `buggy_counterexample` (on `N = 8`, `data 0 = 0x01`).
- [Proof.lean](Proof.lean), [Certificate.lean](Certificate.lean): Top-level source-decoded certificates and `#print axioms` audit entry points.

## 2. Mathematical Specification

For an arbitrary runtime bit count $N \ge 1$ ($N + 7 < 2^{32}$) and packed byte array `data : Nat → BitVec 8` storing bit $i \in \{0, \dots, N - 1\}$ at byte $\lfloor i / 8 \rfloor$, bit offset $i \bmod 8$:

$$\mathrm{allBitsSet}(N, \mathrm{data}) \iff \forall i < N,\ \mathrm{data}(\lfloor i / 8 \rfloor).\mathrm{getLsbD}(i \bmod 8) = \mathrm{true}.$$

The kernel must write `1#8` to output byte `out[0]` if $\mathrm{allBitsSet}(N, \mathrm{data})$ holds, and `0#8` otherwise.

## 3. PTX Implementation

Compiled with `/usr/local/cuda/bin/nvcc -ptx -arch=sm_80 -O2`:
- `buggy.ptx`: 23 PTX instructions (3 `.param` loads, `shr.u32`, `cvta.to.global.u64`, dynamic full-byte loop testing `setp.eq.s16 %rs, 0`, conditional tail byte testing `and.b32` against `0` instead of `mask`, `st.global.u8`, `ret`).
- `fixed.ptx`: 33 PTX instructions (3 `.param` loads, `shr.u32`, `cvta.to.global.u64`, dynamic full-byte loop testing `setp.eq.s16 %rs, 255`, conditional tail byte testing `(tail & ~((-1u) << rem)) == ~((-1u) << rem)`, `st.global.u8`, `ret`).
- **Frontend admission friction exposed**: `nvcc -arch=sm_80 -O2` emits `.pragma "nounroll";` inside loops (both for auto-generated epilogues and with `#pragma unroll 1`), which PTX-Lean's frontend rejects with `"entry directive validation not implemented"`. Removing `.pragma "nounroll";` allows exact `nvcc` instruction streams to decode cleanly.

## 4. Launch and Memory Layout

- Launch geometry: `gridDim = (1, 1, 1)`, `blockDim = (1, 1, 1)`, `clusterDim = (1, 1, 1)` (1 thread `thread0`).
- Global allocations: input packed byte buffer of dynamic size `nBytes p.nBits = (p.nBits + 7) / 8` (alloc `0`), 1-byte output buffer `out` (alloc `1`), and 24-byte `.kernelParam` allocation (alloc `2`, layout `ptr: u64`, `N: u32`, 4-byte pad, `out: u64`).
- Global observation domain covers all `nBytes p.nBits + 1` global bytes (`0..nBytes-1` of alloc `0` and byte `0` of alloc `1`).

## 5. Preconditions

`Pre p initial data` requires:
1. Bit-count bounds: `1 ≤ p.nBits ∧ p.nBits + 7 < 2^32`.
2. Non-wrap: `p.ptrPtr + nBytes p.nBits ≤ 2^64` and `p.outPtr + 1 ≤ 2^64`.
3. Disjointness: `p.ptrPtr + nBytes p.nBits ≤ p.outPtr ∨ p.outPtr + 1 ≤ p.ptrPtr`.
4. Entry parameter bytes match `p.ptrPtr`, `p.nBits`, and `p.outPtr` in alloc `2`.
5. Input bytes `initial ⟨0, k⟩ = .bits (data k)` for all `k < nBytes p.nBits`; all other bytes in `initial` are universally quantified.

## 6. Postconditions

`Post p data final` requires:

```lean
final ⟨1, 0⟩ = .bits (if allBitsSet p.nBits data then 1#8 else 0#8)
```

## 7. Functional Correctness Proof

### 7.1 Execution Trace

`fixed_run_backward` and `fixed_complete_events` in [TraceProof.lean](TraceProof.lean) and [CorrectnessProof.lean](CorrectnessProof.lean) extract the symbolic `O(N/8)`-event trace (`threadStart`, 3 `.param` loads, `p.nBits / 8` dynamic loop `ld.global.u8` events, optional tail `ld.global.u8` when `p.nBits % 8 ≠ 0`, `st.global.u8` of `fixedResultBool p.nBits readByte`, and `threadExit`) from ANY `Complete` execution via induction on loop iterations.

### 7.2 Event Structure

`fixed_writes_cases` in [CorrectnessProof.lean](CorrectnessProof.lean) proves that the only write event in any consistent complete execution is the 1-byte `st.global.u8` to `⟨1, 0⟩` with value `fixedResultBool p.nBits readByte`.

### 7.3 Relation Reasoning

`fixed_write_cause_to_observer` lifts `po` (`fixedStoreInst < fixedExitInst`) composed with `completionSW` (`threadExit → kernelEnd → observer`) into `wgmmaAwareCause`. `fixed_no_dataRace` proves complete race freedom and `noMixedSizeRace` using `hc.programPoints`.

### 7.4 Oracle Reasoning

`fixed_input_eq` applies `ByteGraph.observer_value_of_no_write` uniformly to every loaded byte `k < nBytes p.nBits` (both full-byte loop iterations `0 .. N/8 - 1` and the optional tail byte `N/8`), concluding `readByte k = data k`.

### 7.5 Computational Correctness

`fixedResultBool_eq_allBitsSet` in [BitVecProof.lean](BitVecProof.lean) proves that the kernel's byte-wise `0xFF` loop check plus dynamic tail mask `~((-1u) << (N % 8))` equals the bit-level specification `allBitsSet N data` for all `N ≥ 1` (`N + 7 < 2^32`), purely algebraically without `bv_decide`.

### 7.6 Observer Reasoning

`fixed_universal_correctness` combines `ByteGraph.observer_value_of_latest`, `ObservedExecution.observe_allocated`, `fixed_input_eq`, and `fixedResultBool_eq_allBitsSet` to prove `Post p data e.observe`.

## 8. Non-vacuity Proof

`WitnessSetup.candidate_constraints` in [WitnessProof.lean](WitnessProof.lean) constructs an explicit parametric `O(N/8)`-event `ObservedExecution` and `ConsistencyWitness` discharging all 22 `CandidateConstraints` (reusing `ExecutionGraph.PlainEvents.*`) for arbitrary runtime `N ≥ 1`, instantiating both `fixed_joint_nonvacuity` and `buggy_counterexample` (`N = 8`, `data 0 = 0x01`, where `buggyKernel` writes `1#8` instead of `0#8`).

## 9. Satisfiability of Preconditions

`pre_satisfiable` in [Kernel.lean](Kernel.lean) witnesses `Pre demoParams (initialFor demoParams data ...) data` at disjoint addresses `0x1000` and `0x2000`.

## 10. Validation Results

- **Certificates exported & audited (`#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`)**:
  - `buggy_counterexample`
  - `fixed_universal_correctness`
  - `fixed_joint_nonvacuity`
  - `pre_satisfiable`
  - `source_buggy_counterexample`
  - `source_fixed_certificate`
- **Measured Build Timings (incremental `lake build`, `LEAN_NUM_THREADS=8`, `-j2`)**:
  - `nvcc -ptx -arch=sm_80 -O2`: `0.40s`
  - `SourceProof.lean` (108 LOC): `~28.0s`
  - `BitVecProof.lean` (176 LOC): `4.26s`
  - `StepRules.lean` (848 LOC): `~8.0s`
  - `TraceProof.lean` (1,158 LOC): `25.17s`
  - `CorrectnessProof.lean` (534 LOC): `7.44s`
  - `WitnessProof.lean` (810 LOC): `21.54s`
  - `Proof.lean` (37 LOC): `3.54s`
  - `Certificate.lean` (8 LOC): `3.57s`
  - Total end-to-end engineering wall-clock: `~40.2 min` (`4,086` Lean LOC for 33 fixed PTX instructions = `~124 LOC/instruction`).

## 11. Assumptions and Limitations

- **Frontend `.pragma` rejection**: `nvcc` emits `.pragma "nounroll";` inside compiled loops, which PTX-Lean's frontend rejects with `"entry directive validation not implemented"`, requiring manual removal of `.pragma` lines.
- **Unbounded runtime loop proof blowup**: Supporting an unbounded runtime trip count `N` (instead of a compile-time constant) requires symbolic loop-invariant forward execution, backward induction for oracle extraction, and a parametric `O(N/8)`-event `WitnessSetup` (totaling `4,086` Lean LOC for a 33-instruction single-thread kernel).
