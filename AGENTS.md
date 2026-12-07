# Project rules

- Canonical workspace: SSH hina, /home/zixiang/GPU_Kernel_形式化验证/PTXLean_复现.
- Install, run and check Lean only on hina. Do not install/run Lean on the local Windows computer.
- Keep toolchains in .toolchain/, Python in .venv/, and caches/temp in .isolation/.
- Do not use sudo, system package installs, global elan/lake/Python packages or shell profile edits.
- Run commands through scripts/run.sh or scripts/check.sh. Do not use another project's environment.
- Common/ is only for definitions independent of all kernel-specific choices. Do not generalize by name alone.
- Fixed thread counts, buffer layouts, launch assumptions, fragment-only semantics, memory constraints, and kernel-specific adapters/tests belong in the corresponding kernel directory.
- Each kernel owns its kernel.ptx, Kernel.lean, Proof.lean, README.md and any specialized Python adapters/tests in the same directory.
- Frontend/ contains only the reusable parser and generic source audit tooling.
- No sorry/admit or custom logical axioms. Check theorem dependencies with #print axioms.
- Do not describe the initial straight-line fragment as the full PTX memory model.
- Do not submit GPU jobs, benchmark or install CUDA as part of a Lean proof check.

- README audience already understands the paper. Kernel READMEs explain the concrete computation, thread/address mapping, specification and actual proof dependencies, with source links and implementation excerpts.
- Kernels/README.md documents the general per-kernel directory structure; the root README is an index and project entry point.
- The default Lake library exports kernel models. Register each new Kernel.lean in Kernels.lean; scripts/check.sh must separately check every kernel Proof.lean with Lean. Native proof code export is optional and must not replace source theorem checking.

## Full paper-model reproduction requirement (2026-12-01)

- The user explicitly rejected kernel-specific simplifications and requires the complete modeling scope of the paper, implemented independently where author code is unavailable and as close to the paper as sources permit.
- TwoThreadAdd and SimpleMegakernel use only the common PTX model in Kernel.lean and Proof.lean. The superseded local interpreters and their obsolete adapters have been removed; do not reintroduce them.
- The target is the paper's stated model, including its documented boundaries; do not silently add further omissions, strengthen constraints, replace general axioms with kernel conclusions, impose fixed thread counts in the shared model, or substitute SC interleavings for PTX weak-memory semantics.
- Unsupported semantics must remain explicitly unimplemented and must not be accepted by a fallback, a vacuous predicate, an uninterpreted callback presented as completed semantics, or an assumed observation rule.
- Track definitions, Lean proof checking, semantic review, and end-to-end kernel migration separately. Compiling a module does not certify its faithfulness.
- Preserve each kernel's PTX, specification and all kernel-specific proofs together. General byte/event/order/ISA definitions shared by all kernels belong in Common/PTX/.
- Formalize the paper's observer events and derive observation from the common memory rules. Do not use CounterObservation/OutputObservation as substitutes in the new model.
- Pin PTX ISA 9.4 (CUDA archive 13.4.2), the paper v1, mathematical dependencies and any reference artifact revisions. Do not use the current unversioned PTX page as the pinned source.

## Continuous implementation and reporting (2026-12-01)

- The user explicitly requests continued work until the complete model and migrations are implemented, with a progress report every 120 minutes.
- Keep the active goal running until the objective is actually complete. Do not stop at a foundation checkpoint or ask to continue.
- Track the reporting deadline in .isolation/progress-schedule.json using UTC; present report times in Asia/Shanghai. Report implemented code, verification evidence, remaining scope and actual blockers separately.
- A checkpoint commit or passing build does not change full_model_complete to true. Keep unsupported protocols/instructions explicit until their semantics are implemented and reviewed.

- User-requested build/check timeout is 1800 seconds (2026-12-01). Use asynchronous/logged checks and short polling so this limit does not block progress reporting.


## Batched implementation and proportionate checks (2026-12-07)

- The user explicitly permits several related source changes before checking.
- Default to changed-module and affected-kernel checks; do not run a full
  project regression after every batch or routine source adapter change.
- Reserve full regression for broad core semantic changes or meaningful
  integration milestones where it is needed to verify the claimed result.
- Retain exact transitive-source provenance for reused proof artifacts.
  Targeted success must not be reported as a full-current-project pass.
- All concurrent project tasks share20 CPU and200 GiB;1800 seconds per module.
