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
