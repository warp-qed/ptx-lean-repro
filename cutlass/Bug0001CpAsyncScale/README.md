# Bug0001CpAsyncScale

## 1. Kernel Overview

- **CUTLASS Bug ID**: `BUG-0001` (upstream CUTLASS PR `#3816`)
- **Category**: `SM100 / data_movement / copy_width` (over-wide asynchronous `cp.async` copy into shared memory)
- **Target Routine**: `SM90_U32x2_STSM_N` / `cp.async` scale-factor staged shared-memory copy (`cute::copy` into shared memory)
- **Bug Root Cause**: Issuing an unguarded `cp.async.ca.shared.global` across all 4 CTA threads (full 16-byte / 4-lane copy) when only the first 2 lanes (`tid < 2`, 8 bytes) belong to the valid stage-0 payload silently overwrites the adjacent shared-memory slots `smem[2..3]` that hold live `prevSmem[2..3]` values.
- **Fix Summary**: Guard the `cp.async.ca.shared.global` + `cp.async.commit_group` + `cp.async.wait_group 0` sequence with `setp.ge.u32 %p1, %r_tid, 2; @%p1 bra $L__BB0_2;` so only lanes `0, 1` issue the asynchronous copy while lanes `2, 3` skip it and proceed directly to the CTA-wide `bar.sync 0`.

### 文件与目录导读

- [driver.cu](driver.cu): 4-thread CTA CUDA harness comparing the unguarded 4-lane `cp.async` (`BUGGY_VERSION`) and the 2-lane guarded `cp.async` (`FIXED_VERSION`), compiled with `nvcc -ptx -arch=sm_80 -O2`.
- [buggy.ptx](buggy.ptx), [fixed.ptx](fixed.ptx): Verified SM80 PTX kernels (25 straight-line instructions for `buggy.ptx`; 35 instructions with one forward conditional branch for `fixed.ptx`).
- [export_kernel.py](export_kernel.py): Deterministic PTX-to-Lean exporter (`--check` verified).
- [BuggyPtx.lean](BuggyPtx.lean), [FixedPtx.lean](FixedPtx.lean): Generated `Frontend` PTX AST modules.
- [Kernel.lean](Kernel.lean): `Tid := Fin 4`, `peerTid`, `Params`, `demoParams`, `MemoryEnvironment` (3 global 16-byte buffers + 16-byte `.sharedCTA` + 24-byte `.kernelParam`), `Pre`, `Post`, `pre_satisfiable`, and `observationDomain`.
- [SourceProof.lean](SourceProof.lean): Checked `Frontend` decoding, static `.shared` storage validation, and `decodeSourceLaunch` proofs (`buggy_source_launch_decoded`, `fixed_source_launch_decoded`).
- [StepRules.lean](StepRules.lean): Projection-only `MachineState` rewrite lemmas, BitVec/address identities, and forward/backward execution rules for `ld.param`, `cvta.to.global`, `ld.global`, `st.shared`, `cp.async.ca.shared.global`, `cp.async.commit_group`, `cp.async.wait_group`, `bar.sync`, `ld.shared`, `st.global`, and `bra`.
- [TraceProof.lean](TraceProof.lean): Forward trace lemmas (`buggy_run_forward`, `fixed_run_forward`) and complete backward trace extraction (`fixed_run_backward`) across divergent control-flow paths (`t < 2` taking 16 events vs `t ≥ 2` taking 11 events).
- [CorrectnessProof.lean](CorrectnessProof.lean): Exact 56-event prefix decomposition, CTA barrier synchronization, `cp.async` issue/group-completion causality (`copy_cause_after_cta_barrier`), global data-race freedom, and `fixed_universal_correctness`.
- [WitnessBase.lean](WitnessBase.lean): `CpBarEvents` protocol-discharge helper (allowing `.cpAsync` + `.barrier` alongside ordinary memory/boundary events while discharging all 12 unused protocols and proving phase-rank monotonicity `cause_rank_lt`).
- [WitnessSetup.lean](WitnessSetup.lean): Unified `WitnessSetup` (parameterized by `isBuggy : Bool`), 16-slot `decodePrefix`, phase-monotonic `evRank`, `rf`/`co` relations, and `CpBarEvents` discharge.
- [WitnessOrder.lean](WitnessOrder.lean): Program-point uniqueness/monotonicity (`ppOrd`), event ownership, async identity/origin rules, full CTA barrier protocol (`FullCTABarrierRules`), and rank monotonicity for `po`, `barrierSW`, `completionSW`, `asyncIssueOrder`, `copyReadWriteOrder`, and `groupCompletionOrder`.
- [WitnessMemory.lean](WitnessMemory.lean): Exact write/read classification, `rf`/`co` rank monotonicity, empty `fr` (`fr_empty`), and intra-thread `st.shared <cause cp.async.store` causal ordering (`cause_stSmem_to_cpStore`).
- [WitnessProof.lean](WitnessProof.lean): Assembly of all 22 `CandidateConstraints`, universal `fixed_joint_nonvacuity`, and concrete `buggy_counterexample`.
- [Proof.lean](Proof.lean), [Certificate.lean](Certificate.lean): Top-level source-decoded certificates and `#print axioms` audit entry points.

## 2. Mathematical Specification

Given four 32-bit unsigned stage-0 inputs $s_0 : \mathrm{Fin}\ 4 \to \mathrm{Word32}$ and four 32-bit previous shared-memory values $\mathrm{prev} : \mathrm{Fin}\ 4 \to \mathrm{Word32}$, each CTA thread $t \in \{0, 1, 2, 3\}$ initializes `smem[t] := prev[t]`, conditionally copies `stage0[t] → smem[t]` via `cp.async` when $t < 2$, synchronizes at `bar.sync 0`, reads its cross-CTA peer slot $\mathrm{peer}(t) = (t + 2) \bmod 4$, and stores the result to `out[peer(t)]`. The expected output at slot $j \in \{0, 1, 2, 3\}$ is:

$$\mathrm{expectedOut}(s_0, \mathrm{prev}, j) = \begin{cases} s_0(j) & \text{if } j < 2, \\ \mathrm{prev}(j) & \text{if } j \ge 2. \end{cases}$$

In `buggy.ptx` (pre-PR `#3816`), threads `2` and `3` also execute `cp.async`, overwriting `smem[2..3]` with $s_0(2), s_0(3)$ instead of preserving $\mathrm{prev}(2), \mathrm{prev}(3)$.

## 3. PTX Implementation

- `buggy.ptx`: 25 straight-line SM80 PTX instructions (`ld.param.u64`, `cvta.to.global.u64`, `ld.global.u32`, `st.shared.u32`, `cp.async.ca.shared.global`, `cp.async.commit_group`, `cp.async.wait_group 0`, `bar.sync 0`, `ld.shared.u32`, `st.global.u32`, `ret`).
- `fixed.ptx`: 35 SM80 PTX instructions inserting `setp.ge.u32 %p1, %r1, 2; @%p1 bra $L__BB0_2;` around the `cp.async` / `commit_group` / `wait_group 0` block before converging at `bar.sync 0`.
- **Frontend admission note**: Raw `nvcc -arch=sm_80 -O2` emits `bra.uni` for uniform branches and nested lexical register scopes `{ .reg .pred ...; }`; the PTX-Lean frontend rejects both (`unsupported entry scalar form bra.uni` and `nested lexical scope decoding not implemented`), so `fixed.ptx` uses flat entry-scope `.reg` declarations and standard `@%p1 bra` with identical semantics.

## 4. Launch and Memory Layout

- Launch geometry: `gridDim = (1, 1, 1)`, `blockDim = (4, 1, 1)`, `clusterDim = (1, 1, 1)` (1 CTA, 4 threads).
- Memory allocations:
  - Alloc `0` (`stage0`), `1` (`prevSmem`), `2` (`out`): three pairwise disjoint, 4-byte aligned, non-wrapping 16-byte global buffers.
  - Alloc `3` (`smem`): 16-byte `.sharedCTA` buffer (`StorageSymbol` with `.b32` width, 4 words).
  - Alloc `4`: 24-byte `.kernelParam` entry parameter image (`stage0Ptr`, `prevSmemPtr`, `outPtr`).
- Global observation domain covers all 48 global bytes across `stage0`, `prevSmem`, and `out`.

## 5. Preconditions

`Pre p initial s0 prevSmem` requires:
1. Non-wrapping 16-byte windows `p.base buf + 16 ≤ 2^64`, 4-byte alignment `p.base buf % 4 = 0`, and pairwise disjointness of `stage0`, `prevSmem`, `out`.
2. Entry parameter bytes match `(stage0, prevSmem, out)`.
3. Initial global bytes in alloc `0` and alloc `1` encode `integerBytes 4 (s0 t) i` and `integerBytes 4 (prevSmem t) i`; all other bytes are universally quantified.

## 6. Postconditions

`Post s0 prevSmem final` requires that for every slot `j : Fin 4` and byte `i : Fin 4`:
- `final ⟨2, 4 * j.val + i.val⟩ = integerBytes 4 (expectedOut s0 prevSmem j) i`.

## 7. Functional Correctness Proof

### 7.1 Execution Trace

`fixed_run_backward` in [TraceProof.lean](TraceProof.lean) extracts the exact per-thread trace for every `Complete` execution: 16 events for `t ∈ {0, 1}` (including `cp.async` issue, asynchronous global read, asynchronous shared write, `commit_group`, `wait_group 0`, `bar.sync` arrival/return) and 11 events for `t ∈ {2, 3}` (bypassing `cp.async` directly to `bar.sync 0`).

### 7.2 Event Structure

`fixed_events_eq` in [CorrectnessProof.lean](CorrectnessProof.lean) establishes the exact 56-event prefix decomposition (`kernelStart` + 16 + 16 + 11 + 11 + `kernelEnd`) followed by the 48 observer events, enabling finite `Fin 56` classification of all prefix writes and reads (`fixed_writes_cases`, `fixed_reads_cases`) without relying on `ProgramPoint`s for `.asynchronous` events.

### 7.3 Relation Reasoning

`fixed_shared_write_causes` chains intra-thread `po` + `copyIssueOrder` + `groupCompletionOrder` + `barrierSW` (from `FullCTABarrierRules.nonexempt_thread_synchronizes`) + post-barrier `po` to prove:
- For `t < 2`: `st.shared(t) <cause cp.async.store(t) <cause ld.shared(peer(t))`.
- For `t ≥ 2`: `st.shared(t) <cause ld.shared(peer(t))`, with no other writes to `smem[t]`.
`fixed_no_dataRace` proves complete absence of global and shared data races across all 56+48 events.

### 7.4 Oracle Reasoning

`fixed_prev_eq` and `fixed_s0_eq` establish that every global load (`ld.global` and `cp.async` global read) reads the initial global buffer bytes via `ReadSourceLaw` + `ValueAgreement`. `fixed_smem_read_eq` uses `laws.coherence` (`st.shared <co cp.async.store` for `t < 2`), `CausalityWriteBeforeRead`, and `CausalityReadBeforeWrite` to pin `ld.shared(peer(t))` to `cp.async.store(t)` for `t < 2` and `st.shared(t)` for `t ≥ 2`.

### 7.5 Computational Correctness

Combining `integerBytes_injective 4` with the decoded oracle values proves that thread `t` writes `integerBytes 4 (expectedOut s0 prevSmem (peerTid t)) i` to `out[peerTid t]`.

### 7.6 Observer Reasoning

`fixed_universal_correctness` applies `ByteGraph.observer_value_of_latest` and `ObservedExecution.observe_allocated` over the unique per-slot writer `peerTid j` to prove `Post s0 prevSmem e.observe`.

## 8. Non-vacuity Proof

`WitnessSetup` ([WitnessSetup.lean](WitnessSetup.lean) → [WitnessOrder.lean](WitnessOrder.lean) → [WitnessMemory.lean](WitnessMemory.lean) → [WitnessProof.lean](WitnessProof.lean)) constructs a unified explicit witness parameterized by `isBuggy : Bool` (56 prefix + 48 observer events for `fixed`; 66 prefix + 48 observer events for `buggy`) with a phase-monotonic `evRank` function (`kernelStart=0`, pre-barrier `10..21`, post-barrier `30..33`, `kernelEnd=40`, observers `≥50`) that makes `fr` empty and discharges all 22 `CandidateConstraints`, yielding both `fixed_joint_nonvacuity` and `buggy_counterexample` (`ceS0 = ![1, 2, 99, 100]`, `cePrevSmem = ![0, 0, 10, 20]`).

## 9. Satisfiability of Preconditions

`pre_satisfiable` in [Kernel.lean](Kernel.lean) witnesses `Pre demoParams (initialFor demoParams s0 prevSmem ...) s0 prevSmem` with three disjoint 16-byte global buffers starting at `0x1000`, `0x2000`, and `0x3000`.

## 10. Validation Results

- **Certificates exported & audited (`#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`)**:
  - `buggy_counterexample`
  - `fixed_universal_correctness`
  - `fixed_joint_nonvacuity`
  - `pre_satisfiable`
  - `source_buggy_counterexample`
  - `source_fixed_certificate`
- **Incremental build timings (warm `.lake/build/`, `LEAN_NUM_THREADS=8`, `-j2`)**:
  - `SourceProof.lean`: `39.354s`
  - `StepRules.lean`: `8.855s`
  - `TraceProof.lean`: `22.563s`
  - `CorrectnessProof.lean`: `25.283s`
  - `WitnessBase.lean`: `6.425s`
  - `WitnessSetup.lean`: `10.334s`
  - `WitnessOrder.lean`: `12.238s`
  - `WitnessMemory.lean`: `6.567s`
  - `WitnessProof.lean`: `5.856s` (reduced from `1m37.829s` monolithic draft by 4-way modular split)
- **Commands verified**:
  - `.venv/bin/python cutlass/Bug0001CpAsyncScale/export_kernel.py --check`
  - `bash scripts/run.sh lake build cutlass.Bug0001CpAsyncScale.Certificate`

## 11. Scope and Limitations

- Models a 4-thread CTA (`16 B` full copy vs `8 B` guarded copy) capturing the exact `cp.async` copy-width overrun and cross-thread shared-memory publication semantics (`cp.async` + `commit_group` + `wait_group 0` + `bar.sync 0`).
- Demonstrates two practical PTX-Lean limitations: (a) frontend rejection of `bra.uni` and nested lexical register scopes emitted by `nvcc`, and (b) disqualification from `PlainEvents` requiring a dedicated `CpBarEvents` + 4-module witness stack (`~1,700 LOC`) to discharge all 22 `CandidateConstraints` for a 4-thread kernel.
