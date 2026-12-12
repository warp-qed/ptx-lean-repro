# Project rules

- Canonical execution workspace: SSH hina, /home/zixiang/GPU_Kernel_形式化验证/PTXLean_复现.
- Install and run Lean only in this project's isolated hina environment. Local copies contain source and documentation only.
- Toolchains belong in .toolchain/, Python in .venv/, caches and private run evidence in .isolation/. No sudo, global installation, shell profile changes or GPU jobs.
- All concurrent computational tasks share at most20 CPU and200 GiB in ptx-lean.slice;1800 seconds per Lean module. Use scripts/run.sh or scripts/check_all.sh.
- Implement the complete scope stated in paper2611.04447v1 as independently as necessary. Pin PTX ISA9.4/CUDA13.4.2 and mathematical/source dependencies.
- Every supported instruction uses the same common step and candidate graph. No kernel-specific interpreter or separate legality predicate.
- Common/ contains only kernel-independent model definitions and derived lemmas. Fixed sizes, layouts, launch assumptions, source positions and specialized adapters remain in Kernels/<name>/.
- Common/PTX/ owns the public model; Common/Proof/ owns derived use-side lemmas. Common/PTX must not import Common/Proof, Automation or Kernels. Update the generated module index/navigation after source changes.
- Each kernel owns kernel.ptx, Ptx.lean, Kernel.lean, Proof.lean and README.md plus its specialized proof modules.
- Public reader-facing documentation uses https://github.com/warp-qed/ptx-lean-repro as the code/reference entry. Put host-specific deployment and source-to-mirror operations in Docs/MAINTAINER.md and .github/ORG_MIRROR.md; do not present private checkout access as a reader prerequisite.
- Every README explains its actual files and subdirectories, using proof-stage groups for large directories and a suggested reading order. Generated Common navigation includes module purposes and real Lean declaration examples.
- Kernel READMEs explain actual computation, specification, launch layout and proof dependencies for readers who understand the paper. Use the11 sections specified in Docs/REQUIREMENTS.md.
- Only represented forms are admitted. Unsupported instructions/protocols must fail explicitly; no no-op, vacuous fallback, assumed output or unproved callback.
- Preserve all current asynchronous semantics, proofs and tests. Expand async work only for a core error, necessary protocol or actual next-stage dependency.
- Never strengthen original Kernel Pre to assume correctOracle, noMixed, untainted or expected outputs. Retain the same22 public constraints and their applicability guards.
- Entry parameters and supported parameter aliases read immutable host bytes directly. Ordinary data and collective answers remain Oracle-driven.
- Derive Observer output from common memory rules; never assign the expected result as its semantics.
- Follow the paper's exact-real floating abstraction and documented omissions. Do not add NTA/Fence-SC or infer WGMMA data visibility from issue alone.
- No proof placeholders or custom logical axioms. Allowed theorem axioms are propext, Classical.choice and Quot.sound; audit final theorems and all project declarations.
- Distinguish source correspondence, Lean checking, semantic faithfulness and kernel certificates. Current full-model coverage and semantic-faithfulness flags remain false until supported by evidence.
- Batch related changes. Default to affected-module/kernel checks; use a full regression at a broad semantic or integration milestone. Reused artifacts need successful receipts and exact transitive source identity.
- Report actual progress every120 minutes, using Asia/Shanghai for user-facing times. Keep the private UTC report schedule and never reset it merely for a build or publication.
- Public files contain only current implementations, current explanations, pinned sources and necessary source-bound validation evidence. Do not publish development checkpoints, superseded models or stale progress descriptions.
- Docs/ is the current documentation location. Preserve Git history without rewriting it.
- Current work order: close out existing work against Docs/REQUIREMENTS.md, organize/synchronize, publish completed and pending scope, update the goal plan, then begin the next extension phase.
- The full objective remains incomplete when a repository phase closes. Do not shrink the objective to the existing certificate set.
- `cutlass/` 下的案例目录、模块、定理、脚本与文档一律以上游 PR 或 Issue 编号与目标 kernel 命名（如 `PR3600CtaReduce` / `PR-3600`），禁止使用或残留 `HopperMatmulParam` 等其他案例名。
- 完成验证并通过全部门禁后自动同步推送到 GitHub 远端（按 `Docs/MAINTAINER.md` 与 `.github/ORG_MIRROR.md` 流程；若当前主机未配置 GitHub 认证凭据则明确汇报阻塞点）。

## Lean 4 / Lake 证明组织与编译加速规范

在编写、重构或调试 Lean 4 证明时，始终以“最小化单轮编辑-验证耗时、最大化并行与缓存命中”为原则执行：

1. **模块化拆分，禁止堆砌巨型单文件**
   - 单个证明文件建议控制在 **300–600 行**以内；一旦超过 ~800 行或单次编译超过 30 秒，优先按职责拆分为多个独立子模块（例如：定义/规范、轨迹/执行引理、协议/同步引理、内存/数值引理、最终总定理与非空洞性证明）。
   - 将稳定的定义与基础引理放在上游文件，频繁试错的证明放在叶子文件，确保改尾部时上游 80%+ 直接命中 `.olean` 缓存，同时让模块依赖图（DAG）具备并行宽度。

2. **按场景匹配并发参数（区分跨模块并发与单文件并发）**
   - 先根据机器可用核数和内存配额设定并发上限，避免跨模块并发 × 单文件线程数嵌套导致线程爆炸或 OOM。
   - **全量/多模块构建**：拉高 Lake 跨模块并发 `LEAN_NUM_THREADS`（如 8–16，视配额而定），并将单文件 `lean -j` 设为 `1`（必要时 `2`），优先吃满跨模块 DAG 并行。
   - **单文件调试**：仅编译单个大文件且文件内含多个独立定理时，可临时提高单文件 `lean -j`（如 `-j4`~`-j6`），但最终回落到稳定配置。

3. **先局部增量验证，再全局收口**
   - 调试阶段只执行 `lake build <目标模块>`，避免每次小改都触发全项目重编；修改高频被引用的公共基础模块前，先在局部文件验证方案可行。
   - 仅在阶段性收尾或改动公共语义后，再跑全量构建与完整验收。

4. **主动定位并消除慢 Tactic 与冗余依赖**
   - 单个引理或文件编译明显偏慢（>20–30 秒）时，临时开启 `set_option profiler true` 定位瓶颈，针对性优化：
     - 将全库搜索的 `simp` / `simp_all` 收紧为 `simp only [...]`；
     - 避免在大表达式上直接 `decide` / 展开巨型定义，改用局部抽象、辅助引理或结构化归约；
     - 定期清理未使用的 `import`（可用 `lake shake`），降低每个模块的 `.olean` 反序列化开销和无意义的级联重编。

5. **不以牺牲证明可信度换速度**
   - 任何优化都不得引入 `sorry`、`admit` 或未经允许的 `axiom`；完成后必须对最终定理执行 `#print axioms` 检查，确保仅依赖允许的标准公理。
