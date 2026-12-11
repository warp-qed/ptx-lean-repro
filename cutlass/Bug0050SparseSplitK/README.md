# Bug0050SparseSplitK (`BUG-0050`)

Formal PTX-Lean verification of CUTLASS `BUG-0050` (`data_mapping`, SM80, upstream PR `#3625`), where Split-K 2:4 sparse GEMM omitted `/ kElementsPerElementE` (`8`) when computing the per-slice `E` metadata pointer offset in `include/cutlass/gemm/kernel/sparse_gemm.h`.

## 1. Upstream Bug & Fix

- **Category**: `data_mapping` (SM80)
- **Upstream PR**: CUTLASS PR `#3625`
- **Target file**: `include/cutlass/gemm/kernel/sparse_gemm.h`
- **Root cause (buggy)**: Split-K computes `E` pointer offset as `batch_idx * gemm_k_size / 2` (emitting `shr.u32 %r8, %r7, 1` for `gemm_k_size = 16`, indexing `E[8]` for slice 1) instead of dividing by `kElementsPerElementE` (`8`, i.e., `16 = 2 * 8`, emitting `shr.u32 %r8, %r7, 4`, indexing `E[1]` for slice 1).
- **Buggy vs Fixed PTX diff**: Exact 1-instruction diff out of 35 PTX instructions (`shr.u32 %r8, %r7, 1;` in [buggy.ptx](buggy.ptx) vs `shr.u32 %r8, %r7, 4;` in [fixed.ptx](fixed.ptx)).

## 2. Kernel Geometry & Memory Model Scope

- **Launch geometry**: `gridDim = (1, 1, 2)` (2 Split-K CTAs, `ctaid.z ∈ {0, 1}`), `blockDim = (1, 1, 1)`.
- **Buffers**: 4 non-wrapping, pairwise-disjoint global buffers (`inA : 4 × u32`, `inB : 8 × u32`, `inE : 16 × u32`, `outC : 1 × u32`) plus 36-byte `.param` block (`ptrA, ptrB, ptrE, ptrC, gemm_k_size = 16`).
- **Dynamic indirect 2:4 sparse decode**: Each CTA loads `meta = E[eIndex]`, extracts two 2-bit selectors `sel0 = meta & 3` and `sel1 = (meta >> 2) & 3`, performs data-dependent indirect global loads `B[4*k + sel0]` and `B[4*k + sel1]`, computes `part_k = A[2k]*B[4k+sel0] + A[2k+1]*B[4k+sel1]`, and accumulates into shared global output `C[0]` via inter-CTA `atom.global.relaxed.gpu.add.u32`.

## 3. Source Generation & Admission

- CUDA driver: [driver.cu](driver.cu) compiled with `nvcc -ptx -arch=sm_80 -O2`.
- Generated PTX: [buggy.ptx](buggy.ptx) (35 instructions) and [fixed.ptx](fixed.ptx) (35 instructions).
- Export & check script: [export_kernel.py](export_kernel.py) produces [BuggyPtx.lean](BuggyPtx.lean) and [FixedPtx.lean](FixedPtx.lean).
- **Frontend frictions observed**:
  - `const __restrict__` causes `nvcc` to emit `ld.global.nc.u32` (read-only cache qualifier `.nc`), rejected by `Frontend/Memory.lean`; avoided with plain `uint32_t*` pointers.
  - NVVM fuses `4*k + (meta & 3)` into `bfi.b32`, not admitted by PTX-Lean; prevented with an empty inline `asm("" : "+r"(b_base))` barrier.

## 4. Specification (`Pre` and `Post`)

Defined in [Kernel.lean](Kernel.lean):

- `Pre p initial A B E cInit`: `p.gemmKSize = 16#32`, all 4 global buffers non-wrapping, 4-byte aligned, pairwise disjoint, parameter bytes encode `(p.base .inA, p.base .inB, p.base .inE, p.base .outC, 16#32)`, and initial memory matches `A`, `B`, `E`, `cInit`.
- `Post A B E cInit obs`: observed 4 bytes of `outC` equal `expectedC A B E cInit = cInit + slicePartial A B (E 0) 0 + slicePartial A B (E 1) 1` (mod `2^32`).

## 5. Module Structure

| Module | Role |
|---|---|
| [BuggyPtx.lean](BuggyPtx.lean) / [FixedPtx.lean](FixedPtx.lean) | Exported `PTX.Model.Source.Program` ASTs from `buggy.ptx` / `fixed.ptx` |
| [Kernel.lean](Kernel.lean) | Unified parameterized `sparseProgram (eShift)`, `Params`, `Pre`, `Post`, `expectedC`, `memory`, `observationDomain` |
| [SourceProof.lean](SourceProof.lean) | `buggy_admitted`, `fixed_admitted`, `buggy_lowers`, `fixed_lowers` |
| [StepRules.lean](StepRules.lean) | Per-instruction forward & backward step rules including `atom.global.relaxed.gpu.add.u32` via `evalAtomic_data_provenance` |
| [TraceProof.lean](TraceProof.lean) | 6-phase compositional `runFrom` forward & backward traces (`sparse_run_forward`, `sparse_run_backward`) |
| [CorrectnessProof.lean](CorrectnessProof.lean) | Universal correctness (`fixed_universal_correctness`) via inter-CTA atomic `co` case-split, `RMWAtomicity`, `SingleCopyAtomicity`, and `BitVec 32` commutativity |
| [WitnessProof.lean](WitnessProof.lean) | Rank-based `co`/`rf` witness discharging all 22 `CandidateConstraints`, `fixed_joint_nonvacuity`, and `buggy_counterexample` |
| [Proof.lean](Proof.lean) | Exports all 6 canonical certificates |
| [Certificate.lean](Certificate.lean) | `#print axioms` audit on all 6 certificates |

## 6. Proof Architecture & Highlights

- **Compositional 6-phase trace**: Chaining 36 sequential `MachineState.tick` steps directly caused a Lean `whnf` timeout (>400k/600k heartbeats); splitting into 6 phases (`phase1a`, `phase1b`, `phase2`, `phase3`, `phase4`, `phase5`) reduced `TraceProof.lean` compilation to ~22.5s under default heartbeats.
- **Inter-CTA atomic RMW reasoning**: Because the 2 Split-K CTAs race cleanly on `C[0]` via GPU-scope relaxed atomics (`atom.global.relaxed.gpu.add.u32`), `CorrectnessProof.lean` establishes pairwise moral strength (`g.toByteGraph.strong g.po`), splits on coherence order (`cta0 <co cta1` vs `cta1 <co cta0`), uses `RMWAtomicity` + `SingleCopyAtomicity` to prove the first atomic reads `cInit` and the second reads `cInit + part_first`, and concludes `cInit + part_1 + part_0 = cInit + part_0 + part_1` by `BitVec 32` addition commutativity/associativity.

## 7. Exported Certificates & Axiom Audit

All 6 certificates in [Proof.lean](Proof.lean) are audited in [Certificate.lean](Certificate.lean) and depend solely on `[propext, Classical.choice, Quot.sound]`:

### 7.1 `buggy_counterexample`
Concrete `Consistent`, `Complete` execution of `buggyKernel` with `A = [1, 0, 1, 0]`, `B = [0, 0, 0, 0, 1, 2, 0, 0]`, `E[8] = 1`, all other `E[j] = 0`, `cInit = 0`: slice 1 reads `E[8]` instead of `E[1]`, producing `C[0] = 2 ≠ 1`.

### 7.2 `fixed_universal_correctness`
For every valid layout `p`, `initial`, `(A, B, E, cInit)` satisfying `Pre`, `MachineProfile`, and every `Consistent`, `Complete` `ObservedExecution` of `fixedKernel`, `Post A B E cInit e.observe` holds regardless of which CTA executes its atomic first.

### 7.3 `fixed_joint_nonvacuity`
For every valid `Pre` state and `MachineProfile`, constructs an explicit `Consistent`, `Complete` 2-CTA execution of `fixedKernel` with rank-ordered `co` (`initial < 12 < 25`) discharging all 22 `CandidateConstraints` including `RMWAtomicity` and `SingleCopyAtomicity`.

### 7.4 `pre_satisfiable`
Constructive witness (`demoParams`, `initialFor`) showing `Pre` is satisfiable.

### 7.5 `source_buggy_counterexample`
Source-level counterexample theorem transported through `buggy_admitted` and `buggy_lowers`.

### 7.6 `source_fixed_certificate`
Source-level universal correctness and joint non-vacuity certificate transported through `fixed_admitted` and `fixed_lowers`.

## 8. Build & Verification Commands

```bash
bash scripts/run.sh lake build cutlass.Bug0050SparseSplitK.Certificate
.venv/bin/python cutlass/Bug0050SparseSplitK/export_kernel.py --check
```

## 9. Build Timings & Proof Footprint

- `nvcc -ptx -arch=sm_80 -O2`: `0.81s`
- `Kernel.lean` + `SourceProof.lean`: `37.46s` wall
- `StepRules.lean` (707 LOC): `9.18s` wall
- `TraceProof.lean` (729 LOC): `22.54s` wall
- `CorrectnessProof.lean` (751 LOC): `8.98s` wall
- `WitnessProof.lean` (957 LOC): `19.21s` wall
- `Proof.lean` (34 LOC) + `Certificate.lean` (8 LOC): `3.7s` + `3.66s` wall
- Total Lean LOC: `3,827` (`4,056` with `driver.cu` / `*.ptx`) for 35 fixed PTX instructions (`~109 LOC/instruction`).

## 10. Limitations Highlighted

- `nvcc` read-only cache loads (`ld.global.nc.u32`) and bitfield-insert fusion (`bfi.b32`) are rejected by the current PTX-Lean frontend.
- Straight-line 36-instruction traces hit Lean's `whnf` heartbeat limit unless manually segmented via `runFrom`.
- Discharging `RMWAtomicity`, `SingleCopyAtomicity`, and `SCPerLocation` for a 2-CTA atomic RMW witness requires explicit rank-based `co`/`rf` construction (~957 LOC for `WitnessProof.lean`).

## 11. References

- [Kernel.lean](Kernel.lean)
- [SourceProof.lean](SourceProof.lean)
- [StepRules.lean](StepRules.lean)
- [TraceProof.lean](TraceProof.lean)
- [CorrectnessProof.lean](CorrectnessProof.lean)
- [WitnessProof.lean](WitnessProof.lean)
- [Proof.lean](Proof.lean)
- [Certificate.lean](Certificate.lean)
