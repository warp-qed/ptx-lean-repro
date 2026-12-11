# CUTLASS 形式化验证耗时记录与 PTX-Lean 工程局限性实证报告

本报告汇总了我们在 `ptx-lean-repro` 公共模型（**不修改 `Common/PTX/` 语义、不修改原有 10 个 `Kernels/`、全部证书零 `sorry` 且 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`**）上，对 **4 类不同 CUTLASS 真实 Bug**（共 57 个 `.lean` 文件、**26,774 行 Lean 代码**）完成端到端源码级形式化验证的实测数据与工程瓶颈分析。

---

## 1. 四类 CUTLASS 真实 Bug 总体对比

| Bug 目录 | 上游 PR & 架构 | Bug 类别 | 涉及 PTX 语义机制 | `driver.cu` 行数 | PTX 指令数 (buggy / fixed) | Lean 文件数 | Lean 总行数 (LOC) | 证明膨胀比 (LOC / fixed 指令) | 导出证书数 |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Bug0007CtaReduce](Bug0007CtaReduce/README.md) | PR `#3600` (SM100) | 同步 / 共享内存竞态 (`bar.sync`) | 64 线程 CTA、`.shared`、`shfl.sync`、2× `bar.sync` | 44 | 106 / 108 | 21 | 14,373 | **133.1×** | 6 |
| [Bug0065Umul128](Bug0065Umul128/README.md) | PR `#3520` (SM80) | 数值 / 128 位整数乘法进位丢失 | `mul.lo/hi.u32`、`add.cc.u32`、`addc.u32`、`.b64` 拆拼 | 45 | 31 / 35 | 11 | 2,771 | **79.2×** | 6 |
| [Bug0024RmsNormOffset](Bug0024RmsNormOffset/README.md) | PR `#3926` (SM100) | 内存 / 多 CTA 32 位偏移溢出回绕 | 2 CTA × 2 lane、`mul.wide.u32`、`mul.lo.s64`、`shfl.sync.bfly.b32`、`fma.rn.f32`、`rsqrt.approx.f32` | 42 | 30 / 29 | 11 | 3,985 | **137.4×** | 6 |
| [Bug0001CpAsyncScale](Bug0001CpAsyncScale/README.md) | PR `#3816` (SM100) | 数据搬运 / `cp.async` 拷贝宽度越界 | 4 线程 CTA、条件分支 `bra`、`.shared`、`cp.async.ca.shared.global`、`commit_group`、`wait_group 0`、`bar.sync 0` | 53 | 25 / 35 | 14 | 5,645 | **161.3×** | 6 |
| **合计** | **4 个真实 PR** | **4 种截然不同缺陷类型** | 标量、位向量、浮点、Warp Shuffle、CTA Barrier、异步拷贝 | **184** | **192 / 207** | **57** | **26,774** | **129.3×** | **24** |

> [!IMPORTANT]
> 仅需 **42–53 行 CUDA / 25–35 条 PTX 指令**的微缩核心切片，在 PTX-Lean 中完成“修复前反例 + 修复后全称正确性 + 修复后联合非空洞性 + 源码解码证明”就需要 **2,771–5,645 行手写 Lean 4 证明**（64 线程的 `BUG-0007` 更是高达 **14,373 行**），证明代码相对 PTX 指令的平均膨胀比达到 **79×–161×**。

---

## 2. 各 Kernel 构建与证明阶段实测耗时

所有计时均在 `hina`（112 核 Linux，`ptx-lean.slice` 限额 20 CPU / 200 GiB，`LEAN_NUM_THREADS=8`，`lakefile.toml` 为 `weakLeanArgs = ["-j2"]`）上顺序实测，未并发运行多个 `lake build`。

### 2.1 `BUG-0065`（[Bug0065Umul128](Bug0065Umul128/README.md) — 128 位整数乘法）

- **端到端研发墙钟耗时**（从 `driver.cu` 到 `Certificate` 通过）：约 **42 分钟**（含 `2m03s` 公共依赖重编）
- **各阶段 / 单模块增量构建耗时**（热 `.lake/build/` 缓存）：

| 模块 / 阶段 | 行数 (LOC) | 实测耗时 (Wall) | 备注 |
| --- | ---: | ---: | --- |
| `nvcc -ptx` + `export_kernel.py` | 45 (`driver.cu`) | `94s` | 去除 `.minnctapersm` 与 `bfi.b64` 以通过前端准入 |
| `SourceProof.lean` | 111 | `~20s` | `decodeSourceLaunch` + 全局存储校验 |
| `BitVecProof.lean` | 233 | `6.5s` | 纯 128 位无符号乘法等价性（禁止 `bv_decide`） |
| `StepRules.lean` | 423 | `6.1s` | 35 条标量指令单步规则 |
| `TraceProof.lean` | 411 | `35.8s` | 35 步前向/后向轨迹展开 |
| `CorrectnessProof.lean` | 474 | `6.3s` | 单线程无竞态 + 观察者值定理 |
| `WitnessProof.lean` | 603 | `10.0s` | 复用 `PlainEvents` 构造 22 项约束见证 |
| `Proof.lean` + `Certificate.lean` | 45 | `5.5s` | 6 个证书 `#print axioms` 校验通过 |
| **冷构建全仓 `Audit`** | 31,660 定理 | **`31m14.261s`** | User CPU `121m40s` |

### 2.2 `BUG-0024`（[Bug0024RmsNormOffset](Bug0024RmsNormOffset/README.md) — 多 CTA 32 位索引溢出）

- **端到端研发墙钟耗时**（epoch `1796997966` → `Certificate` epoch `1797002397`）：**`73m51s`**（`4,431s`）；含冷 `Audit`（至 `1797004266`）合计 **`105m00s`**
- **各阶段 / 单模块增量构建耗时**：

| 模块 / 阶段 | 行数 (LOC) | 实测耗时 (Wall) | 备注 |
| --- | ---: | ---: | --- |
| `nvcc -ptx -arch=sm_90a -O2` + 导出 | 42 (`driver.cu`) | `202s` | 去除 `__restrict__` 避免 `ld.global.nc.f32` 被拒 |
| `SourceProof.lean` | 159 | `36.6s` | 2 CTA × 2 lane 源模块解码 |
| `StepRules.lean` | 794 | `7.9s` | `mul.wide.u32`、`shfl.sync.bfly.b32`、`fma.rn.f32`、`rsqrt.approx.f32` |
| `TraceProof.lean` | 553 | **`6.5s`** | **优化前因 `MachineState` 记录更新嵌套触发 `whnf` 超时（`54.8s` 失败）**；改用投影引理后加速 **8.4×** |
| `CorrectnessProof.lean` | 646 | `5.5s` | 跨 CTA 偏移隔离 + Warp Shuffle 对齐 |
| `WitnessBase.lean` | 282 | `6.3s` | `SimpleEvents`（绕过 `PlainEvents` 对 `.shuffle` 的限制） |
| `WitnessProof.lean` | 1,059 | `~20.5s` | 含依赖构建 `1m45.5s`；70 事件见证 + 弱写-写竞态 `co` 构造 |
| `lake build cutlass`（含 `Certificate`） | 2,227 jobs | `7m01.509s` | 增量集成构建 |
| **冷构建全仓 `Audit`** | 33,220 定理 | **`30m52.731s`** | User CPU `109m29.891s`，Sys `17m52.401s`（3,779 jobs） |

### 2.3 `BUG-0001`（[Bug0001CpAsyncScale](Bug0001CpAsyncScale/README.md) — `cp.async` 拷贝宽度越界）

- **端到端研发墙钟耗时**（自 `BUG-0024` Audit 结束 `1797004266` 至 `Certificate` 完成 `1797009045`）：**`79m39s`**（`4,779s`）
- **各阶段 / 单模块增量构建耗时**：

| 模块 / 阶段 | 行数 (LOC) | 实测耗时 (Wall) | 备注 |
| --- | ---: | ---: | --- |
| `SourceProof.lean` | 180 | `39.354s` | User `1m0.898s`；`.sharedCTA` + `.kernelParam` 校验 |
| `StepRules.lean` | 1,078 | `8.855s` | User `12.008s`；含 `cp.async` 前向/后向、分支、Barrier 规则 |
| `TraceProof.lean` | 531 | `22.563s` | User `32.432s`；分叉控制流（`t < 2` 16 事件 vs `t ≥ 2` 11 事件） |
| `CorrectnessProof.lean` | 1,215 | `25.283s` | User `41.465s`；56 事件精确前缀分解 + `cp.async` + `bar.sync` 因果链 |
| `WitnessBase.lean` | 313 | `6.425s` | User `7.809s`；`CpBarEvents` 排除 12 个未用协议 + 阶段秩单调性 |
| `WitnessSetup.lean` | 403 | `10.334s` | User `13.419s`；拆分自单体 1,912 行草稿 |
| `WitnessOrder.lean` | 725 | `12.238s` | User `18.075s`；`FullCTABarrierRules` + 异步/完成序秩单调性 |
| `WitnessMemory.lean` | 332 | `6.567s` | User `8.043s`；读写分类 + 空 `fr` + `st.shared <cause cp.async.store` |
| `WitnessProof.lean` | 379 | `5.856s` | User `5.969s`；**相比单体 1,912 行草稿（`1m37.829s` 且触发方程编译器失败），4 文件拆分使单轮调试耗时缩短 16×** |
| `Proof.lean` + `Certificate.lean` | 45 | `5.138s` | User `3.745s`；6 个证书全部纯公理通过 |

### 2.4 最终全仓验收套件实测耗时（含全部 4 个 CUTLASS Bug）

以下为 `Bug0001CpAsyncScale` 完整集成后、热 `.lake/build/` 缓存下顺序实测的最终验收数据：

| 验收命令 | 实测耗时 (Wall) | User / Sys CPU | 结果与检查规模 |
| --- | ---: | ---: | --- |
| `bash scripts/run.sh lake build cutlass` | `3.774s` | `3.203s` / `1.547s` | PASS（2,241 jobs；4 个 Bug 全部 24 个证书纯公理） |
| `bash scripts/run.sh lake build Tests` | `18.585s` | `20.007s` / `8.291s` | PASS（2,504 jobs） |
| `bash scripts/run.sh lake build Audit` | `51.364s` | `49.287s` / `2.934s` | PASS（3,802 jobs；**全仓审计 34,335 条定理零违规公理**，热缓存；冷全量约 `31m`） |
| `bash scripts/check_all.sh --structure-only` | `1.224s` | `1.042s` / `0.113s` | PASS（1,810 模块，无循环依赖，文档链接全通过，`audit_source_closure: complete`） |
| `bash scripts/check_all.sh --source-only` | `2.408s` | `2.129s` / `0.237s` | PASS（零占位符/自定义公理，10 个原有内核与 11 个可移植闭包完整不变） |
| 4× `export_kernel.py --check` | `< 1s` | — | PASS（4 个 Bug 全部 8 份 PTX ↔ Lean 源 AST 精确匹配） |

---

## 3. 实证发现的 PTX-Lean 六大工程局限性

我们刻意挑选了“**理论上完全属于 PTX-Lean 已建模子集，但对自动化 Agent 编写证明极具挑战**”的 3 类真实 CUTLASS Bug（数值进位、跨 CTA 索引溢出+浮点 Shuffle、分叉控制流+`cp.async`+`bar.sync`），在全流程推进中实证暴露出以下 **6 个结构性瓶颈**：

### 局限 1：真实 `nvcc` 编译产物与 PTX-Lean 前端准入子集存在显著鸿沟

即使目标 CUDA 内核仅使用 PTX-Lean 理论上支持的指令语义，真实 `nvcc` 优化器在 `-O2` 下也会默认生成前端拒绝的语法/指令变体，迫使验证者手动改写 CUDA 源码或规范化 PTX：
- **`BUG-0065`**：`nvcc` 自动发射 `.minnctapersm` 指令与 `bfi.b64` 位域插入指令，前端直接拒收；
- **`BUG-0024`**：`const float* __restrict__ x` 触发 `nvcc` 发射非一致性缓存加载 `ld.global.nc.f32`，超出前端准入范围，必须移除 `__restrict__`；
- **`BUG-0001`**：`nvcc -arch=sm_80 -O2` 对单条件分支自动发射统一分支指令 `bra.uni`（报错 `unsupported entry scalar form bra.uni`）以及词法块内寄存器声明 `{ .reg .pred %p<2>; ... }`（报错 `nested lexical scope decoding not implemented`），必须扁平化为入口级 `.reg` 与标准 `@%p1 bra`。

### 局限 2：`MachineState` 链式记录更新在符号展开中呈指数级膨胀

在 `TraceProof.lean` 中，对 25–35 条 PTX 指令依次展开 `MachineState.run` 时，如果直接 `simp`/`unfold` 展开 `MachineState.write`、`MachineState.advance`、`MachineState.emitMemory` 等记录更新函数，目标表达式会随步数呈指数级膨胀：
- 在 **`BUG-0024`**（29 条指令）中，直接符号执行导致 `whnf` 在 400k heartbeats 超时（`54.8s` 编译失败）；
- 在 **`BUG-0001`** 中，保留嵌套转换函数 `T` 的假设链曾在一次报错中产生 **27 MB** 的 pretty-printed 目标文本。
- **工程代价**：每个新 kernel 都被迫手工构造一整套“仅投影重写引理”（`write_registers`、`advance_registers`、`step_...`）并用 `(congrArg T h_k).trans (step_...)` 手动推进状态机——仅 `StepRules.lean` + `TraceProof.lean` 在 `BUG-0001` 中就占用了 **1,609 行**。

### 局限 3：多态值表示（IEEE 零位浮点提升）阻断纯局部后向轨迹抽取

在 **`BUG-0024`** 中，`shfl.sync.bfly.b32` 传递的是无类型 `.b32` 标量，其后经 `mov.b32` 送入 `add.f32`。由于公共语义中 `MachineState.real .f32 (.bits 32 0) = .ok 0` 允许 32 位全零位向量被隐式提升为实数 `0`，仅在 `shfl.sync` 指令处无法反推出 oracle 返回值必然是 `.real .f32 v`，必须向前跨 2 条指令构造额外的“无故障前推（fault-forward）”反证链，极大增加了自动化 Agent 进行后向 trace 抽取的推理深度。

### 局限 4：`PlainEvents` 抽象脆弱，引入任意单个高级指令即触发全套协议样板爆炸

公共库提供的 `PlainEvents` 仅适用于纯标量/普通内存 kernel（如 `BUG-0065`）。一旦 kernel 包含：
- **1 条 `shfl.sync`**（`BUG-0024`），或
- **1 组 `cp.async` + `bar.sync`**（`BUG-0001`），

该 kernel 立即被 `PlainEvents` 排除在外，证明者必须从零编写专属事件谓词与协议排除模块（`SimpleEvents` 282 行；`CpBarEvents` 313 行），逐一手工证明该执行图中不存在其余 12–14 个未使用的 PTX 协议（`mbarrier`、`mma`、`ldmatrix`、`wgmma`、`bulk_completion`、`copy_mbarrier_completion`、`proxyFence`、`hardwarePlacement` 等），并在跨线程因果链（`wgmmaAwareCause`）上重新推导单调性引理。

### 局限 5：22 项 `CandidateConstraints` 非空洞性见证极度冗长，且对异步+屏障组合极其敏感

为防止前置条件或内存模型公理隐含矛盾（空洞正确性），PTX-Lean 要求为每个 kernel 显式构造完整的 `ObservedExecution` + `ConsistencyWitness` 并逐项验证全部 **22 个 `CandidateConstraints`**：
- 即使对于仅有 **4 个线程**的 `BUG-0001`，见证部分（`WitnessBase` + `WitnessSetup` + `WitnessOrder` + `WitnessMemory` + `WitnessProof`）仍高达 **2,152 行 Lean 代码**（占整个 kernel 证明的 **38%**）；
- 引入 `cp.async` 后，异步事件（`.asynchronous`）没有 `ProgramPoint`，无法沿用基于 `ProgramPoint` 唯一性的通用事件查找，必须采用精确的 56/66 事件前缀索引分解；
- `CoherenceRaceFreedom` 禁止在弱写-写竞态上添加 `co` 边，而在 `BUG-0001` 中同一线程的 `st.shared` 与 `cp.async.store` 写入同一共享内存字节，必须显式证明 `st.shared <cause cp.async.store`（通过 `po` + `copyIssueOrder` → `copyBaseCausality` → `wgmmaAwareCause`）才能合法建立 `co` 边；
- 跨线程 `bar.sync` 发布使得原始事件 ID 序不再单调（线程 3 的 `barArrive` ID 大于线程 0 的 `barReturn` ID），必须手工设计分阶段单调秩函数 `evRank`（`kernelStart=0`, 屏障前 `10..21`, 屏障后 `30..33`, `kernelEnd=40`, 观察者 `≥50`）才能证明 `SCPerLocation`、`CausalityReadBeforeWrite` 与空 `fr`。
- 此外，Lean 4 方程编译器在单体 1,912 行 `WitnessProof.lean` 上因 `let`+`if`+`match` 嵌套触发了 100 次 `failed to generate equational theorem` 与 `1m37.8s` 编译失败；严格按 `AGENTS.md` 拆分为 4 个 330–725 行子模块并改用线性 `ppOrd` 编码后，单轮编译降至 **5.8–12.2 秒**。

### 局限 6：全仓可信审计高延迟与纯公理约束禁止高效自动化决策过程

- **全仓 `Audit` 耗时极高**：每次新增模块接入 `Audit.lean` 后，冷构建全仓审计（33,000+ 条定理的公理依赖扫描）耗时约 **31 分钟墙钟 / 110–122 分钟 User CPU**；
- **禁止 `Lean.ofReduceBool`**：为保证公理纯净（仅 `[propext, Classical.choice, Quot.sound]`），`bv_decide`、`native_decide` 等高效 SAT/SMT/反射决策过程均被禁止，导致 `BUG-0065` 的 128 位位向量进位算术与 `BUG-0024` 的 64 位偏移无溢出引理全部需要手工 `BitVec`/模算术推理。

---

## 4. 总结

通过在 4 类代表性 CUTLASS 真实 Bug 上的端到端验证，我们证明了：
1. **理论表达力强**：PTX-Lean 公共模型无需修改即可同时捕获同步竞态（`BUG-0007`）、128 位整数算术进位缺陷（`BUG-0065`）、16 GiB 虚拟步幅的多 CTA 32 位地址回绕（`BUG-0024`）以及带分叉控制流的 `cp.async` + `bar.sync` 异步拷贝宽度越界（`BUG-0001`），并对全部 4 个 Bug 产出零 `sorry`、纯公理的修复前反例与修复后全称正确性+联合非空洞性证书。
2. **实际工程门槛极高**：在缺乏前端自动规范化、符号状态机自动化策略、`PlainEvents` 组合式协议裁剪以及非空洞性见证生成器的情况下，即使由 LLM Agent 辅助，验证一个 30 行 PTX 的真实 GPU Bug 仍需 **~2,800–5,600 行 Lean 证明**与 **40–80 分钟**的迭代开发（尚未计入 30 分钟冷 `Audit`），表明**证明自动化基础设施（而非底层内存模型表达力）是 PTX-Lean 走向大规模真实 CUTLASS 内核验证的主要瓶颈**。
