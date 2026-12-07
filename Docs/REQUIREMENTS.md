# PTX-Lean-Repro：完整模型复现、架构重构与验证规范

## 1. 总体目标

基于论文《Formalizing PTX in Lean to Prove GPU Kernel Correctness》及 NVIDIA 官方 PTX ISA 规范，继续完善当前仓库。

参考资料：

- 原论文：https://arxiv.org/html/2611.04447
- PTX ISA：https://docs.nvidia.com/cuda/parallel-thread-execution/
- 当前仓库：https://github.com/xzx157/ptx-lean-repro

最终目标是建立一套独立、通用、可复用、语义可靠的 PTX 形式化验证框架，而不是针对每个 Kernel 单独构造能够通过 Lean 检查的简化模型。

所有实现应围绕以下主线组织：

```text
PTX Source
    │
    ▼
Frontend / Parser
    │
    ▼
Program P
    │
    ▼
Kernel Launch K = (P, G, I)
    │
    ▼
Candidate Execution e = (O, n, M)
    │
    ▼
Unified Operational Semantics
    ├── Oracle
    ├── Thread State
    ├── step
    └── Finite Execution
    │
    ▼
Event Generation
    ├── Initialization Events
    ├── Thread Events
    ├── Asynchronous Events
    └── Observer Events
    │
    ▼
Global Memory Model
    ├── Event Relations
    ├── Memory Axioms
    └── Special Construct Constraints
    │
    ▼
Consistent / Complete / Observe
    │
    ├───────────────┐
    ▼               ▼
Functional       Non-vacuity
Correctness      Proof
    │               │
    └───────┬───────┘
            ▼
       Lean Kernel
       Proof Checking
```

上述符号是架构层面的概念表示。具体类型、关系和量化方式应以论文实际语义为准，不要求机械采用相同的数据结构。

---

## 2. 推荐的完整仓库文件结构

以现有仓库为基础，逐步整理为以下结构。

这是目标架构，不要求立即创建所有文件。已有合理模块应优先复用，禁止为了满足目录形式而创建大量空文件、重复实现或进行没有实际价值的重构。

```text
ptx-lean-repro/
│
├── README.md
├── AGENTS.md
├── Common.lean
├── Kernels.lean
├── Tests.lean
├── lakefile.toml
├── lake-manifest.json
├── lean-toolchain
├── toolchain.lock.json
├── model-status.json
├── validation.json
├── .gitignore
│
├── Common/
│   │
│   ├── PTX.lean
│   │
│   ├── PTX/
│   │   │
│   │   ├── Syntax/
│   │   │   ├── Types.lean
│   │   │   ├── Operand.lean
│   │   │   ├── Instruction.lean
│   │   │   ├── Program.lean
│   │   │   └── Validation.lean
│   │   │
│   │   ├── Base/
│   │   │   ├── Value.lean
│   │   │   ├── Byte.lean
│   │   │   ├── Address.lean
│   │   │   ├── Allocation.lean
│   │   │   ├── Memory.lean
│   │   │   ├── Scope.lean
│   │   │   ├── Proxy.lean
│   │   │   └── Thread.lean
│   │   │
│   │   ├── Execution/
│   │   │   ├── Launch.lean
│   │   │   ├── Register.lean
│   │   │   ├── State.lean
│   │   │   ├── Oracle.lean
│   │   │   ├── Status.lean
│   │   │   ├── Step.lean
│   │   │   ├── Run.lean
│   │   │   ├── Execution.lean
│   │   │   └── Complete.lean
│   │   │
│   │   ├── Semantics/
│   │   │   ├── Arithmetic.lean
│   │   │   ├── FloatingPoint.lean
│   │   │   ├── Predicate.lean
│   │   │   ├── ControlFlow.lean
│   │   │   ├── Conversion.lean
│   │   │   ├── Addressing.lean
│   │   │   ├── LoadStore.lean
│   │   │   ├── Atomic.lean
│   │   │   ├── Vector.lean
│   │   │   ├── Packed.lean
│   │   │   ├── Fence.lean
│   │   │   ├── Barrier.lean
│   │   │   ├── Shuffle.lean
│   │   │   ├── AsyncCopy.lean
│   │   │   ├── MBarrier.lean
│   │   │   ├── TMA.lean
│   │   │   ├── LdMatrix.lean
│   │   │   ├── MMA.lean
│   │   │   └── WGMMA.lean
│   │   │
│   │   ├── Events/
│   │   │   ├── EventId.lean
│   │   │   ├── Event.lean
│   │   │   ├── Footprint.lean
│   │   │   ├── Initialization.lean
│   │   │   ├── ThreadEvents.lean
│   │   │   ├── AsyncEvents.lean
│   │   │   ├── ObserverEvents.lean
│   │   │   ├── EventSet.lean
│   │   │   └── ExecutionGraph.lean
│   │   │
│   │   ├── MemoryModel/
│   │   │   │
│   │   │   ├── Relations/
│   │   │   │   ├── Basic.lean
│   │   │   │   ├── ProgramOrder.lean
│   │   │   │   ├── ReadsFrom.lean
│   │   │   │   ├── CoherenceOrder.lean
│   │   │   │   ├── FromRead.lean
│   │   │   │   ├── SCOrder.lean
│   │   │   │   ├── SynchronizesWith.lean
│   │   │   │   ├── MorallyStrong.lean
│   │   │   │   ├── Communication.lean
│   │   │   │   ├── ProxyOrdering.lean
│   │   │   │   └── Causality.lean
│   │   │   │
│   │   │   ├── Axioms/
│   │   │   │   ├── ReadSource.lean
│   │   │   │   ├── ValueAgreement.lean
│   │   │   │   ├── Coherence.lean
│   │   │   │   ├── Atomicity.lean
│   │   │   │   ├── SCPerLocation.lean
│   │   │   │   └── Causality.lean
│   │   │   │
│   │   │   ├── Applicability/
│   │   │   │   ├── Conflict.lean
│   │   │   │   ├── DataRace.lean
│   │   │   │   ├── MixedSizeRace.lean
│   │   │   │   └── Taint.lean
│   │   │   │
│   │   │   ├── Protocols/
│   │   │   │   ├── ReleaseAcquire.lean
│   │   │   │   ├── FenceSC.lean
│   │   │   │   ├── ProxyFence.lean
│   │   │   │   ├── AliasFence.lean
│   │   │   │   ├── Barrier.lean
│   │   │   │   ├── Shuffle.lean
│   │   │   │   ├── AsyncGroup.lean
│   │   │   │   ├── AsyncCopy.lean
│   │   │   │   ├── MBarrier.lean
│   │   │   │   ├── TMA.lean
│   │   │   │   ├── MMA.lean
│   │   │   │   ├── WGMMA.lean
│   │   │   │   └── APISync.lean
│   │   │   │
│   │   │   ├── Witness.lean
│   │   │   └── Consistent.lean
│   │   │
│   │   ├── Observation/
│   │   │   ├── Observer.lean
│   │   │   ├── FinalMemory.lean
│   │   │   └── Observe.lean
│   │   │
│   │   ├── Composition/
│   │   │   ├── KernelSequence.lean
│   │   │   ├── MemoryTransfer.lean
│   │   │   └── APISynchronization.lean
│   │   │
│   │   └── Model.lean
│   │
│   ├── Proof/
│   │   ├── Specification.lean
│   │   ├── Correctness.lean
│   │   ├── NonVacuity.lean
│   │   │
│   │   ├── Execution/
│   │   │   ├── StepLemmas.lean
│   │   │   ├── RunLemmas.lean
│   │   │   ├── TraceLemmas.lean
│   │   │   ├── EventLemmas.lean
│   │   │   └── LoopInvariant.lean
│   │   │
│   │   ├── Relations/
│   │   │   ├── ProgramOrder.lean
│   │   │   ├── ReadsFrom.lean
│   │   │   ├── Coherence.lean
│   │   │   ├── Atomicity.lean
│   │   │   ├── Synchronization.lean
│   │   │   └── Causality.lean
│   │   │
│   │   ├── Values/
│   │   │   ├── OracleLemmas.lean
│   │   │   ├── ByteAgreement.lean
│   │   │   ├── RegisterLemmas.lean
│   │   │   └── ArithmeticLemmas.lean
│   │   │
│   │   ├── Observation/
│   │   │   ├── LatestWrite.lean
│   │   │   ├── UniqueWrite.lean
│   │   │   └── MemoryPreservation.lean
│   │   │
│   │   └── Witness/
│   │       ├── OracleWitness.lean
│   │       ├── RelationWitness.lean
│   │       └── ExecutionWitness.lean
│   │
│   └── Automation/
│       ├── Trace.lean
│       ├── Events.lean
│       ├── Relations.lean
│       ├── Values.lean
│       ├── Observer.lean
│       └── Tactics.lean
│
├── Frontend/
│   ├── README.md
│   ├── vendor/
│   ├── parser/
│   ├── lowering/
│   ├── validation/
│   └── export_lean.py
│
├── Kernels/
│   ├── README.md
│   │
│   ├── TwoThreadAdd/
│   │   ├── README.md
│   │   ├── kernel.ptx
│   │   ├── Kernel.lean
│   │   ├── Proof.lean
│   │   ├── export_kernel.py
│   │   └── test_frontend.py
│   │
│   ├── SimpleMegakernel/
│   │   ├── README.md
│   │   ├── kernel.ptx
│   │   ├── Kernel.lean
│   │   └── Proof.lean
│   │
│   └── <OtherPaperKernel>/
│       ├── README.md
│       ├── kernel.ptx
│       ├── Kernel.lean
│       ├── Proof.lean
│       └── metadata.json
│
├── Tests/
│   ├── README.md
│   │
│   ├── Frontend/
│   │   ├── valid/
│   │   ├── invalid/
│   │   └── test_parser.py
│   │
│   ├── OperationalSemantics/
│   │   ├── Arithmetic.lean
│   │   ├── FloatingPoint.lean
│   │   ├── ControlFlow.lean
│   │   ├── Addressing.lean
│   │   ├── LoadStore.lean
│   │   ├── Atomic.lean
│   │   ├── Vector.lean
│   │   └── Oracle.lean
│   │
│   ├── MemoryModel/
│   │   ├── ReadFrom.lean
│   │   ├── Coherence.lean
│   │   ├── Atomicity.lean
│   │   ├── AcquireRelease.lean
│   │   ├── FenceSC.lean
│   │   ├── Barrier.lean
│   │   ├── MixedSizeRace.lean
│   │   ├── ProxyFence.lean
│   │   ├── Shuffle.lean
│   │   ├── AsyncCopy.lean
│   │   ├── MBarrier.lean
│   │   ├── TMA.lean
│   │   ├── WGMMA.lean
│   │   └── Observer.lean
│   │
│   ├── Integration/
│   │   ├── ExecutionGraph.lean
│   │   ├── Consistent.lean
│   │   ├── Complete.lean
│   │   ├── KernelSequence.lean
│   │   └── NonVacuity.lean
│   │
│   └── Regression/
│
├── Benchmarks/
│   ├── README.md
│   ├── manifest.json
│   ├── Litmus/
│   ├── CorrectKernels/
│   ├── BuggyKernels/
│   └── results/
│
├── Historical/
│   ├── README.md
│   └── LocalModels/
│
├── Docs/
│   ├── ARCHITECTURE.md
│   ├── MODEL_IMPLEMENTATION.md
│   ├── PROOF_WORKFLOW.md
│   ├── PAPER_MAPPING.md
│   ├── ISA_MAPPING.md
│   ├── INSTRUCTION_COVERAGE.md
│   ├── SEMANTIC_AUDIT.md
│   ├── TRUSTED_COMPUTING_BASE.md
│   ├── LIMITATIONS.md
│   └── REPRODUCTION.md
│
├── References/
│   ├── README.md
│   ├── Paper/
│   └── PTX_ISA/
│
└── scripts/
    ├── setup_env.sh
    ├── check_all.sh
    ├── check_frontend.py
    ├── check_axioms.py
    ├── check_placeholders.py
    ├── check_dependencies.py
    ├── check_model_coverage.py
    ├── check_kernels.py
    ├── run_tests.sh
    ├── run_benchmarks.py
    └── generate_report.py
```

### 2.1 文件组织原则

以上目录描述逻辑职责，而不是强制每个概念必须单独占用一个文件。

例如，现有 Relations.lean、ByteGraph.lean、MemoryLaws.lean、Communication.lean 如果已经具有清晰职责，可以暂时保留，待模块规模和依赖关系确实需要拆分时再调整。

要求：

- 不重复定义同一个数学对象。
- 不在不同目录维护多套独立的 PTX 语义。
- 不创建只有占位内容的模块。
- 不为了文件结构改变原论文的数学建模。
- 不允许循环 import。
- 历史模型迁移后不得进入正式公共模型的依赖链。
- 高级机制尚未实现时，应在状态文件中记录，而不是创建虚假的完成接口。

---

## 3. 各目录的具体职责

### 3.1 Common/PTX/Syntax：PTX 程序表示

负责定义 PTX 的静态结构：

- 数据类型。
- 寄存器及操作数。
- 指令类型。
- 指令限定符。
- 程序及标签。
- 指令合法性和目标 SM 支持条件。

主要输出为 Lean 中的程序表示 P。

不应包含具体 Kernel 的数学计算规约。

### 3.2 Common/PTX/Base：基础数学对象

负责定义：

- 整数、浮点及符号数值。
- 字节和字节编码。
- 地址、地址空间及物理存储身份。
- 内存分配和内存映射。
- 线程身份。
- Grid、Block、Cluster 层级。
- Memory Scope。
- Proxy。

这些定义应能够被执行语义和内存模型共同引用。

### 3.3 Common/PTX/Execution：局部执行框架

负责定义：

\[
K=(P,G,I)
\]

以及候选执行 e 所需的数学对象。

主要模块：

| 文件 | 职责 |
|---|---|
| Launch.lean | Kernel 启动配置 |
| Register.lean | 寄存器映射 |
| State.lean | PC、寄存器、Oracle 索引等状态 |
| Oracle.lean | 外部读取及未指定结果接口 |
| Status.lean | Running、Exited、Error 等状态 |
| Step.lean | 统一单步执行入口 |
| Run.lean | 任意有限步执行 |
| Execution.lean | 每线程候选执行及启动级执行 |
| Complete.lean | 执行完成条件 |

核心接口在概念上应类似：

```lean
step :
  Program → Oracle → ThreadState →
  StepResult

run :
  Program → Oracle → Nat → ThreadState →
  RunResult
```

具体签名应与已有实现及论文一致。

所有支持的 PTX 指令必须通过统一 step 执行，不应由具体 Kernel 自行实现独立解释器。

### 3.4 Common/PTX/Semantics：各类指令的局部语义

负责定义不同指令如何：

- 更新寄存器。
- 更新 PC。
- 消费 Oracle。
- 产生事件。
- 改变局部状态。

注意区分 Semantics 与 MemoryModel/Protocols。

例如：

```text
Semantics/Shuffle.lean
    定义 shuffle 指令如何记录本 lane 的输入、
    消费 Oracle、更新目标寄存器并产生事件。

MemoryModel/Protocols/Shuffle.lean
    定义不同 lane 的 shuffle 事件如何匹配，
    以及 Oracle 返回值必须满足什么约束。
```

类似地：

```text
Semantics/MBarrier.lean
    产生 init、arrive、wait 等事件。

MemoryModel/Protocols/MBarrier.lean
    约束对象生命周期、phase、事务计数、
    token 匹配及成功 wait 的同步关系。
```

禁止在局部指令语义中直接假设跨线程通信的最终结果已经正确。

### 3.5 Common/PTX/Events：事件生成及统一执行图

负责构造：

\[
E=
E_{\mathrm{init}}
\cup E_{\mathrm{thread}}
\cup E_{\mathrm{async}}
\cup E_{\mathrm{obs}}
\]

异步事件是否包含于线程生成事件的分类中，应与实际语义一致，避免重复计入。

需要明确：

- 事件身份。
- 事件所属线程或异步操作。
- 字节访问范围。
- 程序顺序所需的元数据。
- 初始化事件。
- 普通线程事件。
- 异步事件。
- Observer 事件。

事件枚举顺序不得被错误地解释为跨线程执行顺序。

### 3.6 Common/PTX/MemoryModel：全局内存模型

这是整个项目的核心。

内部划分为：

```text
MemoryModel/
├── Relations/       # 关系是什么
├── Axioms/          # 关系必须满足什么约束
├── Applicability/   # 公理在什么条件下适用
├── Protocols/       # 特殊 GPU 机制的全局规则
├── Witness.lean     # 候选关系的数学表示
└── Consistent.lean  # 统一一致性定义
```

需要特别说明：Axioms 目录中的“公理”指 PTX 内存模型规定的数学谓词与约束，不代表允许在 Lean 中使用 `axiom` 声明直接假设未经证明的定理。

Consistent 应当是普通 Lean 定义，概念上类似：

```lean
def Consistent (e : Execution K) : Prop :=
  ∃ witness : RelationWitness e,
    MemoryConstraints e witness ∧
    ProtocolConstraints e witness
```

RelationWitness 应包含论文需要存在量化的基础关系。派生关系应按定义构造，而不是全部作为任意可选关系。

禁止针对具体 Kernel 定义具有不同合法性标准的 Consistent。

### 3.7 Common/PTX/Observation：最终内存观察

负责：

- 构造 Observer 读取事件。
- 定义候选最终内存 M。
- 从候选执行中提取观察值。
- 明确 Observer 与 API 完成同步的语义连接。

Observer 必须参与全局事件约束，而不是在 Consistent 检查之后独立计算一个最终内存。

Observe 应提取候选执行中的观察值，不应隐藏一个额外的求解器或直接返回预期输出。

Observer 的正确数值需要通过公共内存公理证明。

### 3.8 Common/PTX/Composition：多 Kernel 组合

负责：

- 顺序 Kernel Launch。
- Kernel 之间的 API 同步。
- 前一 Kernel 最终内存与后一 Kernel 初始内存的连接。
- 规范要求的缓存、Proxy 和可见性约束。

不能简单拼接所有线程事件并添加全局顺序，从而错误加强内存模型。

### 3.9 Common/PTX/Model.lean：统一模型入口

负责提供稳定的公共模型接口。

所有正式 Kernel 应能够通过统一入口访问：

```text
Program
KernelLaunch
Oracle
Execution
step
run
events
Consistent
Complete
Observe
```

避免每个 Kernel 自行选择一组不完整的内存公理。

### 3.10 Common/Proof：共享证明引理

该目录只包含从公共模型严格推导出来的定理及证明工具，不应修改模型本身。

重点积累：

- 线程轨迹展开引理。
- 事件存在性及唯一性引理。
- po 推导引理。
- rf 来源存在性、排除及唯一性引理。
- co 顺序推导引理。
- Causality 路径推导引理。
- 同步关系推导引理。
- Oracle 数值推导引理。
- 字节值与寄存器值转换引理。
- Observer 最新写入值推导引理。
- 无写入区域的内存保持引理。
- 循环不变量辅助引理。
- 非空洞性见证构造引理。

Correctness.lean 和 NonVacuity.lean 可以提供统一的规约接口、证明目标和辅助定理，但不能假设所有 Kernel 自动满足正确性。

### 3.11 Common/Automation：证明自动化

这是后续研究扩展模块。

与基础模型和普通证明引理解耦。

可逐步实现：

- 自动展开有限线程轨迹。
- 自动提取事件结构。
- 自动推导局部程序顺序。
- 自动搜索关系推导链。
- 自动应用 rf 排除规则。
- 自动推导 Oracle 数值。
- 自动处理 Observer 读取来源。
- 自动生成证明子目标。
- Lean 自定义 tactic。

当前阶段不要求完整实现。

自动化工具只能生成 Lean 可以检查的证明，不能通过修改模型、引入未证明假设或隐藏证明目标提高成功率。

### 3.12 Frontend：PTX 导入及转换

负责：

- PTX 解析。
- 转换为 Lean 中的 Instruction 和 Program。
- 保留类型、作用域、限定符和地址空间。
- 检查指令支持情况。
- 核对生成的 Lean 程序与实际 PTX 文件一致。

对于不支持的语法和语义必须明确报错。

禁止静默忽略影响程序含义的指令或限定符。

### 3.13 Kernels：具体验证对象

每个 Kernel 保留独立目录：

```text
Kernels/<KernelName>/
├── README.md
├── kernel.ptx
├── Kernel.lean
├── Proof.lean
├── metadata.json       # 可选
├── export_kernel.py    # 可选
└── test_frontend.py    # 可选
```

各文件职责：

| 文件 | 内容 |
|---|---|
| kernel.ptx | 实际被证明的程序 |
| Kernel.lean | 程序表示、启动配置、数据布局、Pre/Post |
| Proof.lean | 本 Kernel 的所有辅助引理及最终证明 |
| README.md | 计算逻辑、实际证明流程、验证范围 |
| metadata.json | PTX 来源、编译参数、目标 SM、版本及校验信息 |

复杂 Kernel 如果 Proof.lean 过大，可以增加：

```text
Proof/
├── Trace.lean
├── Synchronization.lean
├── DataFlow.lean
├── Invariants.lean
├── Correctness.lean
└── NonVacuity.lean
```

但仍保留 Proof.lean 作为统一证明入口。

所有 Kernel 必须依赖相同的公共模型。

### 3.14 Tests 与 Benchmarks 的区别

Tests 用于检查验证框架自身是否按照预期工作。

Benchmarks 用于评价框架能够验证哪些 Kernel，以及证明自动化的效果。

```text
Tests/
    检查模型和工具本身。

Benchmarks/
    使用模型验证程序，
    评价覆盖率、证明成本和泛化能力。
```

Benchmark 中可以包含：

- 原论文 Kernel。
- 实际正确的 GPU Kernel。
- 含已知错误的 GPU Kernel。
- 不同同步及并行机制的测试程序。
- 内存模型 litmus tests 的实验集合。

Benchmark 可通过 manifest 引用 Kernels 或 Tests 中的原始文件，避免重复保存同一程序并产生版本分歧。

### 3.15 Historical：历史局部模型

原有 TwoThreadAdd 和 SimpleMegakernel 如果尚未迁移，可以保留旧证明供参考。

必须明确区分：

- 局部简化模型。
- 统一公共模型。
- 已迁移 Kernel。
- 尚未迁移 Kernel。

历史模型不得被计入完整模型的 Kernel 验证成果。

### 3.16 Docs：文档及语义审核

| 文件 | 主要职责 |
|---|---|
| ARCHITECTURE.md | 整体架构与模块依赖 |
| MODEL_IMPLEMENTATION.md | 数学模型的实现细节 |
| PROOF_WORKFLOW.md | 具体 Kernel 的证明方法 |
| PAPER_MAPPING.md | 论文段落与 Lean 实现的对应 |
| ISA_MAPPING.md | NVIDIA 规范与 Lean 定义的对应 |
| INSTRUCTION_COVERAGE.md | 指令形式及语义覆盖情况 |
| SEMANTIC_AUDIT.md | 语义审核记录及已发现问题 |
| TRUSTED_COMPUTING_BASE.md | 证明所依赖的信任边界 |
| LIMITATIONS.md | 不支持的行为及外部假设 |
| REPRODUCTION.md | 环境搭建和实验复现方法 |

---

## 4. 规定模块依赖关系

目标依赖关系应当类似：

```text
Syntax ──────┐
             │
Base ────────┤
             ▼
       State / Oracle
             │
             ▼
      Event Types + Semantics
             │
             ▼
           step
             │
             ▼
       Run / Execution
             │
             ▼
       Execution Graph
             │
             ▼
        MemoryModel
        ├── Relations
        ├── Applicability
        ├── Axioms
        └── Protocols
             │
             ▼
    Consistent / Complete / Observe
             │
             ▼
        Common Model
             │
             ▼
         Common Proof
             │
             ├───────────────┐
             ▼               ▼
      Kernel Proof      Automation
```

以上为简化的逻辑依赖图。实际实现中，事件基础类型、关系基础类型等应提前定义，Observation 的事件构造也应在完整事件图形成前接入。

特别要求：

- Common/PTX 不得依赖 Kernels。
- Common/PTX 不得依赖 Benchmarks。
- 公共语义不得依赖具体证明结果。
- Consistent 不得依赖具体 Kernel 的 Post。
- Common/Proof 可以依赖 Common/PTX。
- Automation 可以依赖 Common/Proof。
- Kernel Proof 可以依赖 Common/PTX、Common/Proof 和 Automation。
- Historical 不得进入正式模型及正式 Kernel 的依赖链。

公共模型必须能够独立构建和检查。

---

## 5. 首先审查已有实现

在继续增加功能前，系统审查当前仓库。

重点检查：

1. 各模块是否真正完成连接。
2. 指令是否接入统一 step。
3. 事件是否进入统一执行图。
4. 特殊机制是否进入最终 Consistent。
5. 模型是否忠实于论文及 NVIDIA PTX ISA。
6. 是否错误排除了真实 PTX 允许的执行。
7. 是否将本应证明的结论直接写入定义。
8. 现有 Kernel 是否真正依赖统一模型。
9. 是否存在两套含义不同但名称相同的模型接口。
10. Frontend 是否保持实际 PTX 与 Lean 程序的一致性。

建立以下对应关系：

```text
论文定义
    ↕
NVIDIA PTX ISA
    ↕
Lean 数学定义
    ↕
语义测试
    ↕
具体 Kernel 证明
```

优先复用已有正确实现。不要因为目录调整而重新实现所有模块。

---

## 6. 保证模型语义可靠性

严格区分三个层次：

1. Lean 实现能够编译。
2. Lean 定理能够从当前定义中证明。
3. 当前数学定义忠实描述论文及 PTX ISA。

前两个不能替代第三个。

在明确执行映射、外部假设和适用范围的前提下，功能正确性验证模型应保守覆盖真实 PTX 允许的执行：

\[
E_{\mathrm{PTX}}\subseteq E_{\mathrm{model}}
\]

没有正式证明或充分证据时，不得宣称已经建立这一包含关系。

尤其注意：

- 不得将未指定行为固定为某个结果。
- 不得将弱内存模型简化为顺序一致性模型。
- 不得给异步操作错误地添加普通线程 po。
- 不得扩大 Proxy Fence 的字节覆盖范围。
- 不得混淆指令发出、执行完成及结果可见。
- 不得固定规范允许变化的 vector/packed 访问顺序。
- 不得无条件赋予 Shuffle、WGMMA 正确的跨线程计算结果。
- 不得混淆实数浮点抽象和 IEEE 754 位级语义。
- 不得混淆未定义行为、未指定行为及尚未支持的行为。
- 不得擅自增加原论文省略的公理后仍宣称是完全相同的模型。
- 不得通过排除困难执行使正确性证明变得简单。

对于有意偏离论文、扩展论文或采用更强规范的情况，必须独立记录并解释。

---

## 7. 完善统一 Consistent

总体形式应类似：

\[
Consistent(e)=
\exists rf,co,sc,matching,\ldots,\quad
\bigwedge_i C_i
\]

实际定义以论文为准。

系统检查以下内容：

- 事件身份及所属线程。
- 字节级读取来源。
- Value Agreement。
- Coherence。
- Atomicity。
- SC-per-location。
- Causality。
- Morally Strong。
- Conflict、Data Race、Mixed-size Race 和 Taint。
- Release/Acquire。
- Fence-SC。
- Barrier generation 和参与者匹配。
- Shuffle 匹配。
- Proxy Fence 和 Alias Fence。
- 异步操作及完成组。
- mbarrier 生命周期、phase、token 和事务计数。
- TMA、MMA、WGMMA 等机制。
- Kernel 完成及 API 同步。
- Observer 读取事件。

明确区分：

```text
直接确定的关系
    由局部执行和事件结构确定。

候选关系
    通过存在量词提供。

派生关系
    根据其他关系及同步机制构造。

一致性约束
    限制候选关系和派生关系的合法性。
```

例如，不能将 po、rf、co、sw、causality 全部视为可以任意选择的独立关系。

禁止在 Consistent 中直接指定有利于某个 Kernel 正确性的特殊 rf 或 co 连线。

必须检查所有已经实现的协议是否真正参与最终一致性定义。

---

## 8. 严格规范具体 Kernel 的证明

### 8.1 定义 Pre/Post

每个正式 Kernel 的 Kernel.lean 应包含：

- 真实 PTX 程序表示。
- Kernel Launch。
- 输入输出数据布局。
- Pre。
- Post。

Pre 应描述合法启动和输入条件，而不是直接假设程序执行正确。

禁止：

- 在 Pre 中直接假设输出正确。
- 在 Pre 中直接假设 Oracle 读取到正确值。
- 在 Pre 中直接假设本应证明的事件连线。
- 通过不可满足的 Pre 获得空洞证明。

对于与执行相关、确实必要且无法由当前模型证明的外部假设，应明确命名、解释并单独记录。

### 8.2 全称功能正确性

证明目标：

\[
\forall K,\quad Pre(K)\Rightarrow
\forall e,\quad
Consistent(e)\land Complete(e)
\Rightarrow Post(K,observe(e))
\]

概念性 Lean 接口：

```lean
theorem kernel_correct
    (K : KernelLaunch)
    (hpre : Pre K)
    (e : Execution K)
    (hcons : Consistent e)
    (hcomplete : Complete e) :
    Post K (observe e) := by
  ...
```

证明过程：

```text
任意候选执行 e
    ↓
展开统一 step
    ↓
推导线程轨迹及事件结构 E
    ↓
获得局部程序顺序 po
    ↓
拆开 Consistent
    ↓
获得未知关系及其约束
    ↓
应用通用内存公理
    ↓
推导必要的 rf、co、sw、causality
    ↓
推导 Oracle 数值或性质
    ↓
推导控制流与中间计算
    ↓
推导输出写入
    ↓
推导 Observer 读取值
    ↓
证明 Post
```

实际证明可以在上述步骤之间反复交替，不要求固定的线性顺序。

不需要枚举所有 e，也不需要推出所有关系和所有 Oracle 的具体值。

只需要证明对所有合法完整执行均成立、且足以推出 Post 的性质。

不得未经推导主动选择有利的 Oracle 或全局关系。

### 8.3 非空洞性

每个正式验证的 Kernel 必须证明：

\[
\forall K,\quad Pre(K)\Rightarrow
\exists e,\quad Consistent(e)\land Complete(e)
\]

概念性 Lean 接口：

```lean
theorem kernel_nonvacuous
    (K : KernelLaunch)
    (hpre : Pre K) :
    ∃ e : Execution K,
      Consistent e ∧ Complete e := by
  ...
```

证明过程：

```text
构造 Oracle
    ↓
构造有限执行步数
    ↓
构造候选观察值
    ↓
构造 e
    ↓
统一 step 生成事件
    ↓
构造 rf、co 等必要关系
    ↓
证明所有一致性约束
    ↓
证明 Complete
    ↓
提供合法完整执行的存在性证明
```

此外，需要单独证明至少存在一个满足 Pre 的合法启动，防止 Pre 本身不可满足。

不得将非空洞性证明解释为所有执行必然终止，也不得将其解释为模型已经覆盖全部真实硬件行为。

---

## 9. 增加 Litmus Tests 和语义测试

必须区分四类测试：

| 类型 | 目的 |
|---|---|
| Allowed | 证明选定的规范允许执行能够被模型接受 |
| Forbidden | 证明模型拒绝其明确禁止的执行 |
| Boundary | 检查边界条件 |
| Regression | 防止已修复的语义错误再次出现 |

对于模型有意保守放宽的行为，不应强行要求其拒绝所有真实规范禁止的执行。

### 9.1 局部执行测试

检查：

- 整数计算。
- 除零和取余除零。
- 移位边界。
- 数据类型转换。
- 谓词。
- 分支及 PC。
- 寄存器初始化。
- 地址对齐。
- 地址空间。
- Oracle 消费顺序。
- 向量及 packed 指令。

### 9.2 全局内存模型测试

检查：

- Relaxed 操作允许的非 SC 执行。
- Release/Acquire 作用域。
- Fence-SC 相关约束。
- 原子 RMW。
- Mixed-size Race。
- Proxy Fence 部分字节覆盖。
- Barrier 不同 generation 的匹配。
- Shuffle 的参与 lane 和输入值约束。
- 异步操作的独立性。
- Async Group 完成条件。
- mbarrier phase、token、lifetime 和事务计数。
- TMA 数据移动及可见性。
- WGMMA 同步要求。
- Observer 读取旧值的禁止条件。

### 9.3 端到端测试

尽可能从真实 PTX 开始：

```text
PTX
  ↓
Parser
  ↓
统一 step
  ↓
Execution Graph
  ↓
Consistent / Complete
  ↓
Observer
```

不仅测试孤立辅助函数，也要测试最终模型的整体行为。

对于错误 Kernel，不能仅因为自动证明失败就声称发现 Bug。应尽可能构造合法完整执行违反 Post 的反例见证。

Litmus Tests 是语义审核的重要证据，但不能替代完整的模型可靠性证明。

---

## 10. 建立语义审核与可追踪机制

PAPER_MAPPING.md 应建立类似以下记录：

| 论文内容 | Lean 定义 | 测试 | 状态 |
|---|---|---|---|
| Oracle 与事件生成 | Execution/Oracle.lean 等 | Oracle 测试 | 待审核 |
| 字节级 rf | MemoryModel/Relations/ReadsFrom.lean | ReadFrom 测试 | 待审核 |
| Atomicity | MemoryModel/Axioms/Atomicity.lean | Atomicity 测试 | 待审核 |
| Proxy Causality | ProxyOrdering.lean 等 | ProxyFence 测试 | 待审核 |
| Observer | Observation/Observer.lean | Observer 测试 | 待审核 |

实际路径和章节号必须根据仓库及论文核实，不得将示例表格直接当作真实完成记录。

ISA_MAPPING.md 应记录：

- PTX ISA 版本。
- 规范章节。
- 指令形式及限定符。
- 对应 Lean 定义。
- 采用的语义抽象。
- 与规范之间的已知差异。
- 测试和审核结果。

TRUSTED_COMPUTING_BASE.md 应明确：

- Lean Kernel。
- Lean 和 Mathlib 标准公理。
- PTX Parser。
- PTX 到 Lean 的转换工具。
- 数学语义定义。
- 原始 PTX 与 Lean 程序的一致性。
- 编译器和硬件正确性假设。
- 浮点抽象。
- 未定义行为相关假设。

没有 sorry 或自定义公理，并不代表上述所有信任问题都已经解决。

---

## 11. 调整实现顺序

不要等所有高级 GPU 指令全部实现以后才开始具体 Kernel 的验证。

### Phase 1：基础端到端闭环

优先完善：

- 标量计算。
- 控制流。
- Oracle。
- load/store。
- 字节级事件。
- 基础内存公理。
- Observer。
- 统一 Consistent。
- Complete。

完成 TwoThreadAdd 的正式迁移。

要求：

- 全称功能正确性。
- 非空洞性。
- Pre 可满足性。
- PTX 与 Lean 程序对应。
- 基础 litmus tests。
- 公理依赖检查。

基础闭环可使用明确限定支持范围的公共模型，不允许为了简单 Kernel 更改已实现指令的语义。

### Phase 2：原子与动态控制流

迁移 SimpleMegakernel。

重点验证：

- 原子 RMW。
- Coherence。
- SC-per-location。
- Atomicity。
- Oracle 数值。
- 动态分支。
- 所有合法原子操作顺序。
- Observer 最终内存。

### Phase 3：复杂 GPU 机制

逐步完成：

- Barrier。
- Shuffle。
- Async Copy。
- Proxy Fence。
- mbarrier。
- TMA。
- ldmatrix。
- MMA。
- WGMMA。
- 多 Kernel 组合。

每完成一个机制，应补充规范映射、语义测试和具有实际意义的验证案例。

### Phase 4：原论文案例复现

逐步复现原论文中的具体 Kernel。

核对：

- 原始 PTX 来源。
- 指令覆盖。
- 输入范围。
- 启动配置。
- 数值语义。
- 正确性规约。
- 功能正确性。
- 非空洞性。
- 与论文验证范围的差异。

不得用名称相同但实现明显更简单的 Kernel 替代原论文案例，并宣称完成复现。

---

## 12. 建立统一检查流程

scripts/check_all.sh 应作为统一检查入口。

检查内容包括：

```text
环境版本检查
    ↓
Frontend 生成一致性检查
    ↓
Common 公共模型构建
    ↓
Operational Semantics Tests
    ↓
Memory Model Litmus Tests
    ↓
Integration Tests
    ↓
Kernel Proof 构建
    ↓
非空洞性及 Pre 可满足性检查
    ↓
公理依赖检查
    ↓
占位证明检查
    ↓
模块依赖检查
    ↓
生成 validation.json
```

禁止：

- 使用 sorry。
- 使用 admit。
- 使用自定义公理绕过证明。
- 使用未经证明的性质作为公共定理。
- 隐藏构建失败。
- 将没有运行的测试报告为通过。
- 将历史局部模型的证明计入完整模型成果。

检查脚本应覆盖最终定理及其依赖，而不仅仅检查几个选定的基础引理。

---

## 13. 改进状态文件

model-status.json 应反映实际模型状态，而不是仅使用 implemented 或 complete。

每个模块建议记录：

```json
{
  "name": "ProxyOrdering",
  "module": "actual/module/path",
  "implementation": "partial",
  "connected_to_step": null,
  "connected_to_event_graph": false,
  "connected_to_consistent": false,
  "lean_build_passed": null,
  "semantic_tests_passed": null,
  "semantic_review": "pending",
  "paper_mapping": [],
  "isa_mapping": [],
  "known_limitations": []
}
```

null 表示尚未检查或不适用，具体含义应通过 schema 明确区分。以上仅为数据结构示意，不能直接填充为真实状态。

对于 Kernel，记录：

- 是否具有真实 PTX。
- Frontend 是否已核对。
- 使用的模型。
- 是否迁移至统一模型。
- 正确性证明状态。
- 非空洞性证明状态。
- Pre 可满足性状态。
- 外部假设。
- 已知限制。

所有状态必须依据实际代码和验证结果更新。

---

## 14. 为后续证明自动化研究保留接口

未来希望研究如何从 PTX、Pre 和 Post 自动构造 Lean 证明。

目标工作流：

```text
PTX + Pre + Post
    ↓
Proof Agent
    ├── Trace Analysis
    ├── Event Extraction
    ├── Relation Reasoning
    ├── Oracle Reasoning
    ├── Invariant Generation
    ├── Observer Reasoning
    └── Witness Construction
    ↓
Lean Proof
    ↓
Lean Feedback
    ↓
Proof Repair
```

当前优先保证：

- 公共接口稳定。
- 事件结构可分析。
- 关系定义清晰。
- 共享引理可组合。
- 证明子目标可定位。
- Lean 错误信息可利用。
- 具体 Kernel 证明具有可参考的完整过程。

不要在公共模型尚未可靠时，提前引入大量 Agent 工作流或自动化代码。

后续 Benchmarks 应能够评价：

- Kernel 验证成功率。
- 全称正确性证明成功率。
- 非空洞性证明成功率。
- 证明生成时间。
- Token 消耗。
- Lean 反馈及修复次数。
- 人工干预量。
- 跨 Kernel 泛化能力。
- 已知错误 Kernel 的反例发现能力。

---

## 15. Kernel README 文档规范

每个 Kernel 的 README 应按照以下结构编写：

```text
1. Kernel Overview
2. Mathematical Specification
3. PTX Implementation
4. Launch and Memory Layout
5. Preconditions
6. Postconditions
7. Functional Correctness Proof
   7.1 Execution Trace
   7.2 Event Structure
   7.3 Relation Reasoning
   7.4 Oracle Reasoning
   7.5 Computational Correctness
   7.6 Observer Reasoning
8. Non-vacuity Proof
9. Satisfiability of Preconditions
10. Validation Results
11. Assumptions and Limitations
```

要求：

- 使用真实 Lean 定理及引理名称。
- 给出对应源码链接。
- 明确每个证明步骤的输入、输出及作用。
- 根据具体 Kernel 的计算和同步特点组织证明。
- 不机械套用其他 Kernel 的证明过程。
- 不使用不存在的定理、虚假的实验结果或占位结论。

---

## 16. 执行方式及汇报要求

首先读取现有代码、README、AGENTS.md、状态文件及最新提交，检查当前架构与上述目标之间的差异。

不要立即全面重构。

优先完成：

1. 明确实际模块依赖。
2. 找出重复语义和 Kernel 特化模型。
3. 审查统一 step 及事件生成。
4. 完成统一 Consistent 的基础闭环。
5. 建立语义测试。
6. 迁移第一个 Kernel。
7. 持续完善复杂机制。
8. 根据实际需要增量调整目录。

每一批修改后：

- 执行相关模块检查。
- 执行统一检查。
- 更新 model-status.json 和 validation.json。
- 记录实际通过及失败的项目。
- 提交职责清晰的 Git commit。
- 明确尚未完成的内容。
- 汇报发现的语义风险。
- 说明接下来的实现目标。

所有构建和测试继续在 hina 的项目隔离环境中进行，遵守现有 CPU、内存、存储和进程资源限制，不影响其他用户及项目。

优先评价真实语义覆盖、模型接入程度、验证闭环及证明可信度，而非代码行数、文件数、提交数或定理数量。

## 17. 最终验收标准

最终项目必须满足：

1. 具有统一的 PTX 指令及执行语义。
2. 具有统一的 Oracle 和候选执行模型。
3. 具有统一的字节级事件图。
4. 具有统一的内存关系及 Consistent。
5. 具有统一的 Complete 和 Observer。
6. 具有与论文及 NVIDIA 规范对应的语义审核记录。
7. 具有独立的语义测试和回归测试。
8. 多个不同类型的 Kernel 使用同一个公共模型。
9. 每个正式 Kernel 完成全称功能正确性证明。
10. 每个正式 Kernel 完成非空洞性证明。
11. 不通过自定义公理或占位证明绕过验证。
12. 所有结果能够通过统一脚本复现。
13. 明确记录模型的适用范围、抽象及外部假设。
14. 公共模型、共享证明引理、具体 Kernel 和未来证明自动化相互解耦。

现在开始审查当前仓库，在保持已有正确实现的基础上增量推进，不要仅输出修改计划、创建空目录或停留在文档修改阶段。
