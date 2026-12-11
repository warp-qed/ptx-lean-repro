# Bug0018PipelineTail (`BUG-0018`)

Formal PTX-Lean verification of CUTLASS `BUG-0018` (`control_flow`, SM90, upstream PR `#2275`), where the warp-specialized FP8 blockwise-scaling GEMM mainloop (`include/cutlass/gemm/collective/sm90_mma_tma_gmma_ss_warpspecialized_fp8_blockwise_scaling.hpp`) omitted the `if (k_tile_count == 1)` guard before its pipelined prologue/epilogue consumer tail, causing the consumer thread to read an unproduced shared-memory stage (`smem[1]`) when `k_tile_count == 1`.

## 1. Upstream Bug & Fix

- **Category**: `control_flow` (SM90)
- **Upstream PR**: CUTLASS PR `#2275`
- **Target file**: `include/cutlass/gemm/collective/sm90_mma_tma_gmma_ss_warpspecialized_fp8_blockwise_scaling.hpp`
- **Root cause (buggy)**: The consumer executes a 2-stage software-pipelined mainloop (`prologue` loading stage 0 → steady-state loop over `k_tile_count - 2` tiles → `epilogue` reading the final stage) without checking `k_tile_count == 1`. When `k_tile_count == 1`, unsigned subtraction wraps or skips the steady-state loop and still executes the epilogue load from `smem[1]`, consuming stale/uninitialized shared memory (and corrupting the accumulated result).
- **Fix (fixed)**: Guard the tail stage so that `k_tile_count == 1` executes only the prologue tile (`smem[0]`), `k_tile_count == 2` executes prologue + epilogue (`smem[0], smem[1]`), and `k_tile_count ≥ 3` executes prologue + steady-state loop + epilogue (`smem[0..k_tile_count-1]`).

## 2. Kernel Geometry & Memory Model Scope

- **Launch geometry**: `gridDim = (1, 1, 1)`, `blockDim = (2, 1, 1)` (1 CTA, 2 warp-specialized threads: `tid = 0` producer, `tid = 1` consumer).
- **Shared memory & synchronization**: `.shared` array of 17 × `u32` (68 bytes): `smem[0..15]` for up to 15 pipeline tiles (`1 ≤ kTiles ≤ 15`) and `smem[16]` (offset 64) for the release/acquire completion flag.
  - Producer (`tid = 0`) loops `i = 0 .. kTiles - 1`, copying `A[i] → smem[i]`, then publishes `st.release.cta.shared::cta.u32 [smem + 64], 1`.
  - Consumer (`tid = 1`) spins on `ld.acquire.cta.shared::cta.u32 %r, [smem + 64]` until non-zero (`s ≥ 0` arbitrary spin iterations), then executes the 3-phase software-pipelined sum over `smem[0 .. kTiles - 1]` and stores the result to `out[0]`.
- **Buffers**: Global input `A : 16 × u32`, global output `out : 1 × u32`, 20-byte `.param` block `(ptrA, ptrOut, kTiles)`, and 68-byte `.shared` block.

## 3. Source Generation & Admission

- CUDA driver: [driver.cu](driver.cu) compiled with `nvcc -ptx -arch=sm_90 -O2`.
- Generated PTX: [buggy.ptx](buggy.ptx) (50 lowered instructions) and [fixed.ptx](fixed.ptx) (54 lowered instructions).
- Export & check script: [export_kernel.py](export_kernel.py) produces [BuggyPtx.lean](BuggyPtx.lean) and [FixedPtx.lean](FixedPtx.lean).
- **Frontend frictions observed**:
  - `nvcc -O2` automatically unrolls small loops and emits `.pragma "nounroll";` if `#pragma unroll 1` is written, both rejected by the PTX-Lean parser; suppressed using an empty inline `asm volatile("" : "+r"(i))` barrier.
  - `nvcc -arch=sm_90 -O2` emits `bra.uni` for standard `if (tid == 0) { ... } else { ... }`, rejected by `Frontend/Scalar.lean`; avoided using two sequential `if` blocks separated by `asm volatile("" : "+r"(tid))`.

## 4. Specification (`Pre` and `Post`)

Defined in [Kernel.lean](Kernel.lean):

- `Pre p initial A`: `1 ≤ p.kTiles ≤ 15`, non-wrapping, 4-byte aligned, pairwise-disjoint global buffers `A` (64 B) and `out` (4 B), parameter bytes encode `(p.aBase, p.outBase, p.kTiles)`, initial memory matches `A[0..15]`, and initial shared flag `smem[16] = 0#32` (notice `smem[0..15]` are intentionally unconstrained!).
- `Post p A obs`: observed 4 bytes of `out[0]` equal `expectedSum A p.kTiles = ∑_{i < kTiles} A[i]` (mod `2^32`).

## 5. Module Structure

| Module | Role |
|---|---|
| [BuggyPtx.lean](BuggyPtx.lean) / [FixedPtx.lean](FixedPtx.lean) | Exported `PTX.Model.Source.Program` ASTs from `buggy.ptx` / `fixed.ptx` |
| [Kernel.lean](Kernel.lean) | `buggyProgram`, `fixedProgram`, `Params`, `Pre`, `Post`, `expectedSum`, `memory`, `observationDomain`, `pre_satisfiable` |
| [SourceProof.lean](SourceProof.lean) | `buggy_admitted`, `fixed_admitted`, `buggy_source_launch_decoded`, `fixed_source_launch_decoded` |
| [StepRules.lean](StepRules.lean) | Per-instruction forward & backward step rules (incl. `st.release.cta` / `ld.acquire.cta`, `shl`, `add`, `setp`, `bra`) |
| [FixedProducerTrace.lean](FixedProducerTrace.lean) | Inductive forward & backward producer loop traces for arbitrary `1 ≤ kTiles ≤ 15` |
| [FixedConsumerTrace.lean](FixedConsumerTrace.lean) | Inductive forward (`s = 0`) & backward (arbitrary spin count `s ≥ 0`) consumer traces across all 3 control-flow branches (`kTiles = 1`, `kTiles = 2`, `3 ≤ kTiles ≤ 15`) |
| [BuggyTraceProof.lean](BuggyTraceProof.lean) | Forward producer & consumer traces for `buggyProgram` at `demoParams` (`kTiles = 1`) |
| [CorrectnessProof.lean](CorrectnessProof.lean) | Cross-thread `acquireReleaseSW` causality proof, shared-memory race freedom, and `fixed_universal_correctness` for arbitrary `1 ≤ kTiles ≤ 15` and arbitrary consumer spin count `s` |
| [WitnessBase.lean](WitnessBase.lean) | Generic `PlainEvents` + release/acquire `build_unique_writer_constraints` discharger for all 22 `CandidateConstraints` |
| [FixedWitnessProof.lean](FixedWitnessProof.lean) | Parametric `1 ≤ kTiles ≤ 15` witness using indexed `PfxKind` and `fixed_joint_nonvacuity` |
| [BuggyWitnessProof.lean](BuggyWitnessProof.lean) | Concrete `kTiles = 1` counterexample witness (`smem[1] = 1#32` stale) and `buggy_counterexample` |
| [Proof.lean](Proof.lean) | Exports all 6 canonical certificates |
| [Certificate.lean](Certificate.lean) | `#print axioms` audit on all 6 certificates |

## 6. Proof Architecture & Highlights

- **Runtime-parameterized loops & unbounded spin-wait**: Unlike straight-line kernels, both the producer loop (`kTiles` iterations) and the consumer spin-wait loop (arbitrary `s ≥ 0` failed `ld.acquire` reads returning `0#32` before reading non-zero) are proved by structural induction (`Nat.rec` / strong induction on remaining steps).
- **Cross-thread `acquireReleaseSW` causality**: In [CorrectnessProof.lean](CorrectnessProof.lean), `st.release.cta` (producer) → `rf` → `ld.acquire.cta` (consumer) establishes `acquireReleaseSW`, chaining `po` from `st.shared smem[j]` to `st.release` and from `ld.acquire` to `ld.shared smem[j]` to prove `st.shared <cause ld.shared` for every `0 ≤ j < kTiles`, ruling out reading stale initial `smem[j]`.
- **Indexed `PfxKind` witness decomposition**: A naive `18 × 18` nested `if/else` witness exceeded Lean's 400k heartbeat limit; replacing it with an indexed inductive `PfxKind K id` + `graph_event?_cases` brought [FixedWitnessProof.lean](FixedWitnessProof.lean) down to `34.68s` wall with zero warnings.

## 7. Exported Certificates & Axiom Audit

All 6 certificates in [Proof.lean](Proof.lean) are audited in [Certificate.lean](Certificate.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`:

### 7.1 `buggy_counterexample`
Concrete `Consistent`, `Complete` execution of `buggyKernel` at `demoParams` (`kTiles = 1`) with `A = 0` and initial stale `smem[1] = 1#32`: the consumer omits the `kTiles == 1` tail guard, reads stale `smem[1] = 1#32`, and writes `out[0] = 1#32 ≠ 0#32 = expectedSum A 1`.

### 7.2 `fixed_universal_correctness`
For every valid layout `p` (`1 ≤ p.kTiles ≤ 15`), `initial`, `A : Fin 16 → Word32` satisfying `Pre`, arbitrary `MachineProfile`, and every `Consistent`, `Complete` `ObservedExecution` of `fixedKernel` (with any number `s ≥ 0` of consumer spin iterations), `Post p A e.observe` holds.

### 7.3 `fixed_joint_nonvacuity`
For every valid `Pre` state (`1 ≤ p.kTiles ≤ 15`, arbitrary `A`) and arbitrary `MachineProfile`, constructs an explicit `Consistent`, `Complete` 2-thread execution of `fixedKernel` (`15 + 3*kTiles + 68` events) discharging all 22 `CandidateConstraints`.

### 7.4 `pre_satisfiable`
Constructive witness (`demoParams`, `initialFor`) showing `Pre` is satisfiable.

### 7.5 `source_buggy_counterexample`
Source-level counterexample theorem transported through `buggy_source_launch_decoded`.

### 7.6 `source_fixed_certificate`
Source-level universal correctness and joint non-vacuity certificate transported through `fixed_source_launch_decoded`.

## 8. Build & Verification Commands

```bash
bash scripts/run.sh lake build cutlass.Bug0018PipelineTail.Certificate
.venv/bin/python cutlass/Bug0018PipelineTail/export_kernel.py --check
```

## 9. Build Timings & Proof Footprint

- `nvcc -ptx -arch=sm_90 -O2`: `0.82s`
- `Kernel.lean` (366 LOC) + `SourceProof.lean` (177 LOC): `57.35s` wall
- `StepRules.lean` (997 LOC): `8.17s` wall
- `FixedProducerTrace.lean` (557 LOC): `13.29s` wall
- `FixedConsumerTrace.lean` (940 LOC): `20.30s` wall
- `BuggyTraceProof.lean` (316 LOC): `11.85s` wall
- `CorrectnessProof.lean` (847 LOC): `8.57s` wall
- `WitnessBase.lean` (294 LOC): `5.09s` wall
- `FixedWitnessProof.lean` (907 LOC): `34.68s` wall
- `BuggyWitnessProof.lean` (633 LOC): `16.05s` wall
- `Proof.lean` (32 LOC) + `Certificate.lean` (8 LOC): `3.42s` + `3.99s` wall
- Total Lean LOC: `6,271` (`6,553` with `driver.cu` / `*.ptx`) for 54 fixed PTX instructions (`~116 LOC/instruction`).

## 10. Limitations Highlighted

- `nvcc -O2` loop unrolling (`.pragma "nounroll";`) and uniform branches (`bra.uni`) are rejected by the PTX-Lean frontend.
- `omega` hangs (>120s) on `BitVec 32` literal `4294967295#32` (`-1` in `.s32` loop decrement), and `try rfl` triggers `maxRecDepth` unary reduction on `4294967295#32` unless normalized via explicit modular arithmetic lemmas.
- Parametric runtime loops (`1 ≤ kTiles ≤ 15`), unbounded acquire spin-wait (`s ≥ 0`), and 3-branch pipelined control flow amplify both trace extraction and parametric witness construction (`6,271` Lean LOC across 14 modules; ~91.7 min wall-clock engineering time).

## 11. References

- [Kernel.lean](Kernel.lean)
- [SourceProof.lean](SourceProof.lean)
- [StepRules.lean](StepRules.lean)
- [FixedProducerTrace.lean](FixedProducerTrace.lean)
- [FixedConsumerTrace.lean](FixedConsumerTrace.lean)
- [BuggyTraceProof.lean](BuggyTraceProof.lean)
- [CorrectnessProof.lean](CorrectnessProof.lean)
- [WitnessBase.lean](WitnessBase.lean)
- [FixedWitnessProof.lean](FixedWitnessProof.lean)
- [BuggyWitnessProof.lean](BuggyWitnessProof.lean)
- [Proof.lean](Proof.lean)
- [Certificate.lean](Certificate.lean)
