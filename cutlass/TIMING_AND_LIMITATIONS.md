# CUTLASS 形式化验证耗时记录与 PTX-Lean 工程局限性实证报告

本报告汇总了我们在 `ptx-lean-repro` 公共模型（**不修改 `Common/PTX/` 语义、不修改原有 10 个 `Kernels/`、全部证书零 `sorry` 且 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`**）上，对 **7 类不同 CUTLASS 真实 Bug**（覆盖全部 7 个内核缺陷类别，共 **92 个 `.lean` 文件、40,958 行 Lean 代码、42 个纯公理导出证书**）完成端到端源码级形式化验证的实测数据与工程瓶颈分析。

---

## 1. 七类 CUTLASS 真实 Bug 总体对比

| Bug 目录 | 上游 PR & 架构 | Bug 类别 | 涉及 PTX 语义机制 | `driver.cu` 行数 | PTX 指令数 (buggy / fixed) | Lean 文件数 | Lean 总行数 (LOC) | 证明膨胀比 (LOC / fixed 指令) | 导出证书数 |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Bug0007CtaReduce](Bug0007CtaReduce/README.md) | PR `#3600` (SM100) | `sync`：共享内存竞态 (`bar.sync`) | 64 线程 CTA、`.shared`、`shfl.sync`、2× `bar.sync` | 44 | 106 / 108 | 21 | 14,373 | **133.1×** | 6 |
| [Bug0065Umul128](Bug0065Umul128/README.md) | PR `#3520` (SM80) | `numeric`：128 位整数乘法进位丢失 | `mul.lo/hi.u32`、`add.cc.u32`、`addc.u32`、`.b64` 拆拼 | 45 | 31 / 35 | 11 | 2,771 | **79.2×** | 6 |
| [Bug0024RmsNormOffset](Bug0024RmsNormOffset/README.md) | PR `#3926` (SM100) | `memory_access`：多 CTA 32 位偏移溢出 | 2 CTA × 2 lane、`mul.wide.u32`、`mul.lo.s64`、`shfl.sync.bfly.b32`、`fma.rn.f32`、`rsqrt.approx.f32` | 42 | 30 / 29 | 11 | 3,985 | **137.4×** | 6 |
| [Bug0001CpAsyncScale](Bug0001CpAsyncScale/README.md) | PR `#3816` (SM100) | `data_movement`：`cp.async` 拷贝宽度越界 | 4 线程 CTA、条件分支 `bra`、`.shared`、`cp.async.ca.shared.global`、`commit_group`、`wait_group 0`、`bar.sync 0` | 53 | 25 / 35 | 14 | 5,645 | **161.3×** | 6 |
| [Bug0063BitAndReduce](Bug0063BitAndReduce/README.md) | PR `#3531` (SM80) | `computation`：`logical_and` 替代 `bit_and` 归约 | 1 CTA × 1 线程、动态长度循环（`1 ≤ n ≤ 16`）、`and.b32` vs `setp.ne`/`selp` 归约、`bra` | 41 | 23 / 33 | 11 | 4,086 | **123.8×** | 6 |
| [Bug0050SparseSplitK](Bug0050SparseSplitK/README.md) | PR `#3625` (SM80) | `data_mapping`：Split-K 2:4 稀疏元数据 `E` 偏移错位 | 2 Split-K CTA、动态 2-bit 间接查表、`shr.u32 1` vs `shr.u32 4`、跨 CTA `atom.global.relaxed.gpu.add.u32` | 89 | 35 / 35 | 10 | 3,827 | **109.3×** | 6 |
| [Bug0018PipelineTail](Bug0018PipelineTail/README.md) | PR `#2275` (SM90) | `control_flow`：Warp-Specialized 流水线尾部缺 `k == 1` 保护 | 2 线程生产者/消费者、`st.release.cta`/`ld.acquire.cta` 无界自旋等待、参数化循环（`1 ≤ K ≤ 15`）、3 分支流水线控制流 | 57 | 50 / 54 | 14 | 6,271 | **116.1×** | 6 |
| **合计** | **7 个真实 PR** | **7/7 类内核缺陷全覆盖** | 标量、位向量、浮点、Shuffle、Barrier、`cp.async`、动态循环、跨 CTA 原子 RMW、`release`/`acquire` 流水线 | **371** | **300 / 329** | **92** | **40,958** | **124.5×** | **42** |

> [!IMPORTANT]
> 仅需 **41–89 行 CUDA / 23–54 条 PTX 指令**的微缩核心切片，在 PTX-Lean 中完成“修复前反例 + 修复后全称正确性 + 修复后联合非空洞性 + 源码解码证明”就需要 **2,771–6,271 行手写 Lean 4 证明**（64 线程的 `BUG-0007` 更是高达 **14,373 行**），证明代码相对 PTX 指令的平均膨胀比稳定在 **79×–161×**（总体均值 **124.5×**）。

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

- **端到端研发墙钟耗时**（epoch `1797004266` → `Certificate` epoch `1797009045`）：**`79m39s`**（`4,779s`）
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

### 2.4 `BUG-0063`（[Bug0063BitAndReduce](Bug0063BitAndReduce/README.md) — `bit_and` vs `logical_and` 动态循环归约）

- **端到端研发墙钟耗时**（epoch `1797011486` → `Certificate` epoch `1797013895`）：**`40m09s`**（`2,409s`）
- **各阶段 / 单模块增量构建耗时**：

| 模块 / 阶段 | 行数 (LOC) | 实测耗时 (Wall) | 备注 |
| --- | ---: | ---: | --- |
| `nvcc -ptx -arch=sm_80 -O2` | 41 (`driver.cu`) | `0.40s` | 需绕过 `#pragma unroll 1` 发射的 `.pragma "nounroll";` |
| `SourceProof.lean` | 108 | `~28.0s` | 23 buggy / 33 fixed 指令解码与存储校验 |
| `BitVecProof.lean` | 176 | `4.26s` | 按位与归约结合律与掩码性质 |
| `StepRules.lean` | 848 | `~8.0s` | `and.b32`、`setp.ne`、`selp`、循环回边分支规则 |
| `TraceProof.lean` | 1,158 | `25.17s` | 运行时参数 `1 ≤ n ≤ 16` 的归纳前向/后向循环轨迹 |
| `CorrectnessProof.lean` | 534 | `7.44s` | 全称归约正确性（任意 `n`、任意 `BitVec 32` 输入） |
| `WitnessProof.lean` | 810 | `21.54s` | 变长事件前缀的 22 项约束见证 + 反例（`n = 2, [2, 1]`） |
| `Proof.lean` + `Certificate.lean` | 45 | `3.54s` + `3.57s` | 6 个证书 `#print axioms` 纯公理通过 |

### 2.5 `BUG-0050`（[Bug0050SparseSplitK](Bug0050SparseSplitK/README.md) — Split-K 2:4 稀疏元数据偏移 + 跨 CTA 原子 RMW）

- **端到端研发墙钟耗时**（epoch `1797013937` → `Certificate` epoch `1797017019`）：**`51m22s`**（`3,082s`）
- **各阶段 / 单模块增量构建耗时**：

| 模块 / 阶段 | 行数 (LOC) | 实测耗时 (Wall) | 备注 |
| --- | ---: | ---: | --- |
| `nvcc -ptx -arch=sm_80 -O2` | 89 (`driver.cu`) | `0.811s` | 需去除 `__restrict__`（`ld.global.nc.u32`）并用内联 `asm` 阻断 `bfi.b32` 融合 |
| `Kernel.lean` + `SourceProof.lean` | 381 + 108 | `37.464s` | 35 指令（buggy/fixed 仅 1 条 `shr.u32` 移位常数差） |
| `StepRules.lean` | 707 | `9.177s` | 含 `atom.global.relaxed.gpu.add.u32`（`evalAtomic_data_provenance`） |
| `TraceProof.lean` | 729 | `22.536s` | 6 阶段 `runFrom` 组合轨迹（避免 36 步直连 `whnf` 超时） |
| `CorrectnessProof.lean` | 751 | `8.978s` | 跨 CTA 原子 `co` 双向分情况 + `RMWAtomicity` + `SingleCopyAtomicity` |
| `WitnessProof.lean` | 957 | `19.211s` | 2-CTA 原子 RMW 秩序 `co`/`rf` 见证（`initial < 12 < 25`）+ 反例 |
| `Proof.lean` + `Certificate.lean` | 34 + 8 | `3.653s` + `3.658s` | 6 个证书 `#print axioms` 纯公理通过 |

### 2.6 `BUG-0018`（[Bug0018PipelineTail](Bug0018PipelineTail/README.md) — SM90 Warp-Specialized 流水线尾部保护）

- **端到端研发墙钟耗时**（epoch `1797017054` → `Certificate` epoch `1797022556`）：**`91m42s`**（`5,502s`）——本次 7 个案例中耗时最长、结构最复杂的新增证明
- **各阶段 / 单模块增量构建耗时**：

| 模块 / 阶段 | 行数 (LOC) | 实测耗时 (Wall) | User / Sys CPU | 备注 |
| --- | ---: | ---: | ---: | --- |
| `nvcc -ptx -arch=sm_90 -O2` | 57 (`driver.cu`) | `0.820s` | — | 需用 `asm volatile` 阻断自动循环展开与 `bra.uni` 发射 |
| `Kernel.lean` + `SourceProof.lean` | 366 + 177 | `57.349s` | `1m31.911s` / `4.376s` | 50 buggy / 54 fixed 指令 + 68 B `.shared` 校验 |
| `StepRules.lean` | 997 | `8.169s` | `10.702s` / `1.852s` | 含 `st.release.cta` / `ld.acquire.cta` / 分支与位移规则 |
| `FixedProducerTrace.lean` | 557 | `13.287s` | `19.839s` / `1.843s` | 任意 `1 ≤ K ≤ 15` 生产者循环归纳前向/后向轨迹 |
| `FixedConsumerTrace.lean` | 940 | `20.298s` | `28.940s` / `2.120s` | 任意自旋次数 `s ≥ 0` + 3 分支流水线（`K=1`, `K=2`, `3≤K≤15`） |
| `BuggyTraceProof.lean` | 316 | `11.849s` | `16.924s` / `1.890s` | `demoParams` (`K = 1`) 缺陷轨迹 |
| `CorrectnessProof.lean` | 847 | `8.570s` | `11.194s` / `1.686s` | 跨线程 `acquireReleaseSW` 因果链与共享内存无竞态 |
| `WitnessBase.lean` | 294 | `5.090s` | `4.601s` / `1.645s` | 复用 `PlainEvents` + `rel/acq` 通用 22 项约束构建器 |
| `FixedWitnessProof.lean` | 907 | `34.679s` | `58.396s` / `2.342s` | 索引归纳 `PfxKind K id` 参数化见证（绕过 `18×18` `split_ifs` 心跳超时） |
| `BuggyWitnessProof.lean` | 633 | `16.051s` | `22.781s` / `1.750s` | `smem[1] = 1#32` 脏读反例见证 |
| `Proof.lean` + `Certificate.lean` | 32 + 8 | `3.421s` + `3.990s` | `2.776s` + `3.372s` | 6 个证书 `#print axioms` 纯公理通过 |

### 2.7 最终全仓验收套件实测耗时（含全部 7 个 CUTLASS Bug）

以下为全部 7 个 CUTLASS Bug 完整集成后顺序实测的最终验收数据（总计 35m25s）：

| 验收命令 | 实测耗时 (Wall) | User / Sys CPU | 结果与检查规模 |
| --- | ---: | ---: | --- |
| `bash scripts/run.sh lake build cutlass` | `7m03.501s` | `18m37.780s` / `1m06.695s` | PASS（2,285 jobs；7 个 Bug 全部 42 个证书纯公理） |
| `bash scripts/run.sh lake build Tests` | `3m01.805s` | `22m23.362s` / `3m21.257s` | PASS（2,505 jobs） |
| `bash scripts/run.sh lake build Audit` | `25m15.946s` | `101m09.079s` / `16m52.755s` | PASS（3,863 jobs；**全仓审计 37,757 条定理零违规公理**） |
| `bash scripts/check_all.sh --structure-only` | `1.283s` | `1.079s` / `0.128s` | PASS（1,871 模块，无循环依赖，文档链接全通过，`audit_source_closure: complete`） |
| `bash scripts/check_all.sh --source-only` | `2.425s` | `2.207s` / `0.217s` | PASS（零占位符/自定义公理，10 个原有内核与 11 个可移植闭包完整不变） |
| 7× `export_kernel.py --check` | `< 1s` | — | PASS（7 个 Bug 全部 14 份 PTX ↔ Lean 源 AST 精确匹配） |

---

## 3. 实证发现的 PTX-Lean 九大工程局限性

在覆盖全部 7 类真实 CUTLASS 内核缺陷（同步、数值、内存越界、异步数据搬运、归约计算、稀疏数据映射、流水线控制流）的端到端形式化验证中，我们系统性实证了以下 **9 个结构性瓶颈**：

### 局限 1：真实 `nvcc` 编译产物与 PTX-Lean 前端准入子集存在系统性鸿沟

即使目标 CUDA 内核仅使用 PTX-Lean 理论上完全支持的指令语义，真实 `nvcc -O2` 编译器仍会默认生成多种前端拒收的合法 PTX 语法/优化指令，迫使验证者反复手工改写 CUDA 源码或插入空内联汇编屏障：
- **`.minnctapersm` 与 `bfi.b64` / `bfi.b32`**：`BUG-0065`（`bfi.b64`）、`BUG-0050`（`nvcc` 自动把 `4*k + (meta & 3)` 融合为 `bfi.b32`）均被前端拒收；
- **非一致性只读加载 `ld.global.nc.*`**：`BUG-0024`（`ld.global.nc.f32`）和 `BUG-0050`（`ld.global.nc.u32`）只要形参带 `const __restrict__` 即触发拒收；
- **统一分支 `bra.uni` 与词法嵌套作用域**：`BUG-0001`（SM80）和 `BUG-0018`（SM90）在标准 `if/else` 上被 `nvcc -O2` 编译为 `bra.uni`，被 `Frontend/Scalar.lean` 拒收；
- **循环展开指示符 `.pragma "nounroll";`**：`BUG-0063` 和 `BUG-0018` 中 `#pragma unroll 1` 会让 `nvcc` 发射 `.pragma "nounroll";`，而 PTX-Lean 词法/语法解析器直接拒绝所有 `.pragma`，被迫用 `asm volatile("" : "+r"(i))` 曲折抑制自动展开。

### 局限 2：`MachineState` 链式记录更新在符号展开中呈指数级膨胀

在 `TraceProof.lean` 中，对 25–54 条 PTX 指令依次展开 `MachineState.run` 时，直接展开 `MachineState.write` / `advance` / `emitMemory` 会使目标项随步数呈指数级膨胀：
- **`BUG-0024`**（29 指令）：直连展开触发 400k heartbeats 超时（`54.8s` 失败），改用投影引理降至 `6.5s`（**8.4×** 加速）；
- **`BUG-0050`**（35 指令）：直连 36 步 `tick` 在 400k/600k heartbeats 全部超时，必须手动切分为 6 段 `runFrom` 组合阶段才降至 `22.5s`；
- **`BUG-0001`**：保留嵌套转移函数 `T` 的假设链曾在一次类型错误中输出 **27 MB** 的 pretty-printed 目标文本。
- **工程代价**：每个新 kernel 都被迫手工编写 400–1,000 行专属 `StepRules.lean` 与状态投影推进脚本。

### 局限 3：大位向量字面量（`4294967295#32`）触发 `omega` 挂起与 `whnf` 栈溢出

在 **`BUG-0018`** 中，CUDA 循环递减 `k_tile_count - 1` 被 `nvcc` 降级为 `add.s32 %r, %r, -1`（无符号 32 位表示 `4294967295#32`）：
- 直接运行 `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega` 导致 `omega` **挂起超过 120 秒**无响应；
- 在通用宏 `reg_step` 中于归约前调用 `try rfl` 会触发 Lean 内核 `whnf` 对 `4294967295` 做一元自然数展开，直接击穿 `maxRecDepth`；
- 在目标含 `2^32` 时运行 `simp only [Nat.pow_succ, Nat.pow_zero]` 会把 `2^32` 展开为 32 层嵌套乘积导致超时。
- 必须手工拆分 `reg_simp`（不含 `try rfl`）并预先证明显式模运算引理后，才能安全交给 `omega`。

### 局限 4：多态值表示（IEEE 零位浮点提升）阻断纯局部后向轨迹抽取

在 **`BUG-0024`** 中，`shfl.sync.bfly.b32` 传递无类型 `.b32` 标量，其后送入 `add.f32`。由于公共语义允许 `MachineState.real .f32 (.bits 32 0) = .ok 0` 隐式提升全零位向量为实数 `0`，局部无法在 `shfl.sync` 处反推 oracle 返回值类型为 `.real .f32 v`，必须向前跨 2 条指令构造额外的“无故障前推（fault-forward）”反证链。

### 局限 5：运行时参数化循环、无界自旋与多分支流水线成倍放大证明工程量

对比直行内核（`BUG-0065` 2,771 LOC）与含运行时循环/无界自旋的内核（`BUG-0063` 4,086 LOC、`BUG-0018` 6,271 LOC）：
- 一旦循环次数 `K`（`1 ≤ K ≤ 15`）是运行时 `.param` 参数、或消费者存在**无界自旋等待**（`s ≥ 0` 次 `ld.acquire` 读到 `0` 后才读到 `1`），无法使用定长轨迹展开，必须在 `FixedProducerTrace.lean` 和 `FixedConsumerTrace.lean` 上手写双层结构归纳（按剩余步数强归纳 + 按迭代计数归纳），并分别覆盖 `K = 1`、`K = 2`、`3 ≤ K ≤ 15` 三条流水线控制流分支（`BUG-0018` 仅轨迹证明就占 **1,813 行**）；
- 即使只是把事件列表长度从常数变为参数化表达 `15 + 3*K`，在 `FixedWitnessProof.lean` 中用朴素 `18 × 18` 嵌套 `if/else` 分类事件 ID 即击穿 400k heartbeats，必须重构为依赖索引归纳类型 `PfxKind K id` 并将 10 个性质引理全部外提，才得以在 `34.7s` 内通过。

### 局限 6：`PlainEvents` 抽象脆弱，引入任意高级指令即触发全套协议样板爆炸

公共库 `PlainEvents` 仅覆盖纯标量/普通内存（含 `release`/`acquire` 与 `atom`，故 `BUG-0065`、`BUG-0063`、`BUG-0050`、`BUG-0018` 可复用）。但只要引入 **1 条 `shfl.sync`**（`BUG-0024`）或 **1 组 `cp.async` + `bar.sync`**（`BUG-0001`），立即被 `PlainEvents` 排除，必须手写 280–315 行专属事件谓词逐一排除其余 12–14 个未用协议并在 `wgmmaAwareCause` 上重建单调性引理。

### 局限 7：22 项 `CandidateConstraints` 非空洞性见证极度冗长且对并发模式高度敏感

每个 kernel 均须显式构造 `ObservedExecution` + `ConsistencyWitness` 并逐项证明全部 **22 项 `CandidateConstraints`**：
- **跨 CTA 原子 RMW（`BUG-0050`）**：不能套用单写者模板，必须显式构造非空 `co` 全序（`initial < 12 < 25`）、处理 `fr`、并手工验证 `RMWAtomicity` 与 `SingleCopyAtomicity`（`WitnessProof.lean` 达 **957 行**）；
- **异步拷贝 + 屏障（`BUG-0001`）**：4 线程见证拆分为 5 个文件共 **2,152 行**（占该案例 38%），须手工设计分阶段秩函数 `evRank` 并在同线程 `st.shared` 与 `cp.async.store` 间证明 `copyBaseCausality`；
- **参数化流水线（`BUG-0018`）**：修复后参数化见证 + 修复前反例见证共 **1,834 行**（`WitnessBase` + `FixedWitnessProof` + `BuggyWitnessProof`）。

### 局限 8：单体大证明文件易触发 Lean 4 方程编译器与心跳退化

实践表明，单文件超过 ~1,000 行或单个定理内含多层 `let`/`if`/`match` 嵌套极易触发剧烈退化（如 `BUG-0001` 单体 1,912 行 `WitnessProof` 耗时 `1m37.8s` 且触发 100 次 `failed to generate equational theorem`；`BUG-0018` 单体 `WitnessProof` 触发 400k heartbeats 超时）。严格按 `AGENTS.md` 规范拆分为 300–900 行子模块并外提辅助引理后，单文件编译均稳定在 **5–35 秒**。

### 局限 9：全仓可信审计高延迟与纯公理约束禁止高效自动化决策过程

- **全仓 `Audit` 耗时极高**：冷构建全仓公理审计（扫描 34,000+ 条定理）耗时约 **31 分钟墙钟 / 110–122 分钟 User CPU**（热增量 `Audit` 也需约 **50–60 秒**）；
- **禁止 `Lean.ofReduceBool`**：为保证公理纯净（禁止 `bv_decide`、`native_decide`），所有位向量算术（`BUG-0065` 128 位进位、`BUG-0063` 位掩码归约、`BUG-0050` 稀疏 2-bit 解码、`BUG-0024` 64 位地址无溢出）均须手工构造 Lean 证明。

---

## 4. 总结

通过在覆盖 **全部 7 类内核缺陷**的 7 个真实 CUTLASS PR（`#3600`, `#3520`, `#3926`, `#3816`, `#3531`, `#3625`, `#2275`）上的端到端形式化验证，我们得出两项实证结论：
1. **底层模型理论表达力充足**：不修改 `Common/PTX/` 任何语义，PTX-Lean 即可完整捕获同步竞态、128 位算术进位、跨 CTA 索引溢出 + Warp Shuffle、分叉 `cp.async` + `bar.sync`、运行时动态循环归约、跨 CTA 稀疏间接查表 + `atom.relaxed.gpu` RMW，以及 SM90 Warp-Specialized `st.release`/`ld.acquire` 无界自旋流水线尾部保护等 7 类真实缺陷，并对全部 7 个 Bug 产出 **42 个零 `sorry`、纯标准公理的端到端源码级证书**。
2. **证明自动化基础设施是核心规模瓶颈**：在缺乏前端自动规范化、符号状态机自动化策略、组合式协议裁剪以及自动化非空洞性见证生成器的情况下，即使由 LLM Agent 驱动，验证一个 23–54 条 PTX 指令的真实 GPU Bug 仍需 **2,771–6,271 行 Lean 4 证明**（平均 **124.5 LOC/指令**）与 **40–92 分钟**迭代研发。真正限制 PTX-Lean 推广到大规模生产 CUTLASS 内核的不是内存模型理论能力，而是前端准入摩擦与手工轨迹/见证样板的工程复杂度。
