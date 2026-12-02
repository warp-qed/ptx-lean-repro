# SimpleMegakernel：用原子计数器分配两个任务

> 状态：本目录现有证明使用历史局部模型，不计入完整论文模型的复现完成。新通用模型正在 Common/PTX/ 中重建，尚未迁移本 kernel。见 [模型实施记录](../../MODEL_IMPLEMENTATION.md)。

本例对应论文 [§4.2](https://arxiv.org/html/2611.04447v1#S4.SS2) 的 simple megakernel。这里独立实现其 PTX 和证明；程序增加显式参数加载，标签改名为 `JOB_X/JOB_Y/FINISH`。来源与差异见 [source.json](source.json)。

验证状态：正确性、合法完成执行的存在性、两种任务顺序、具体布局、内存保持及重复 ticket 排除均已通过 Lean 检查；报告定理只依赖 propext、Quot.sound。检查对应源码见 [validation.json](../../validation.json)。

## 1. 计算与启动配置

启动两个 CTA，每个 CTA 只有一个线程。三个独立的全局 u32 单元为 `counter`、`x`、`y`；只有计数器的初值被限定为 0，两个输出的初值任意。

每个 CTA 执行同一段程序：

```text
ticket = atomic_fetch_add(counter, 1)
if ticket == 0: x = 1
elif ticket == 1: y = 2
return
```

要证明的是：

$$
(x,y,\mathrm{counter})=(1,2,2).
$$

CTA 编号不预先决定任务。模型的 `Tid := Fin 2` 区分两个 CTA；PTX 的 `.reqntid 1,1,1` 约束各 CTA 的块尺寸，网格为两个 CTA 是本例的建模范围。

## 2. PTX 和控制流

[kernel.ptx](kernel.ptx) 共 15 条指令，其中前 3 条加载计数器和输出地址。

| PC | 执行内容 | 后继 |
| --- | --- | --- |
| 0–2 | 加载 counter/x/y 参数地址 | 下一条 |
| 3 | `atom.global.relaxed.gpu.add.u32`：返回旧值并写回旧值加 1 | 4 |
| 4–5 | 比较 ticket 与 0，满足时进入写 x 的分支 | 9 或 6 |
| 6–7 | 比较 ticket 与 1，满足时进入写 y 的分支 | 12 或 8 |
| 8 | 其他 ticket 直接结束 | 14 |
| 9–11 | 写 x=1，再跳到结束 | 14 |
| 12–13 | 写 y=2 | 14 |
| 14 | `ret` | 退出 |

`Kernel.lean` 的 [step](Kernel.lean#L48) 处理真实 PC、谓词寄存器和分支；[run](Kernel.lean#L92) 按 PC 取指。任务分配由原子返回值决定，模型没有顺序执行两个 CTA 来代替并发执行。

[full_events](Proof.lean#L61) 先在 [run_four](Proof.lean#L18) 中确定原子操作后的状态，再在 zero_path/one_path/other_path 中计算实际路径；对任意 oracle 推出线程事件：

$$
E_t =
[\operatorname{RMW}(c,q_t,q_t+1)]
\mathbin{+\!\!+}
\begin{cases}
[\operatorname{Store}(x,1)] & q_t=0,\\
[\operatorname{Store}(y,2)] & q_t=1,\\
[] & \text{其他情况},
\end{cases}
$$

其中 `q_t = e.oracle t 0`。尚未应用内存约束时，其他 ticket 分支也保留在执行模型中。

## 3. 规约和具体范围

[Pre](Kernel.lean#L170) 要求三个地址均为 64 位范围内的 4 字节对齐地址，且互不相同；初始内存满足 `I(counter)=0`。调用方还需保证实际分配有效、没有其他 kernel 或 host 并发修改这三个单元。

[Post](Kernel.lean#L176) 精确约定：

```lean
def Post (p : Params) (final : Mem) : Prop :=
  final p.x = 1 ∧ final p.y = 2 ∧ final p.counter = 2
```

所有值均为 `BitVec 32`，RMW 的加法按模 `2^32` 计算。本例从 0 连续增加两次，所以这两个结果恰好为 1 和 2。

## 4. 证明过程

### 4.1 确定完整执行中实际发生的操作

[full_events](Proof.lean#L61) 分别展开 ticket 为 0、为 1、为其他值的三个路径。[full_exited](Proof.lean#L64) 证明执行 15 步已退出，[run_normalized](Proof.lean#L67) 证明任意步数的运行等于把步数截到 15 后的运行。因此候选执行的有限步数范围覆盖任意长运行。

对任意完成候选执行，[complete_events](Proof.lean#L75) 用退出后的状态不变性，将实际历史化为上面的事件轨迹。[atomic_member](Proof.lean#L95)、[atomic_values](Proof.lean#L100) 因而给出：每个 CTA 的历史中恰好出现一个 RMW 事件，其读值为 `q_t`、写值为 `q_t+1`。两次 RMW 都访问同一个 counter。

### 4.2 从原子约束推出两个 ticket

`Consistent` 选择一个 `first : Tid` 表示 coherence 中先发生的 RMW，再选择 `rf : Tid → Option Tid`；`none` 表示初始化，`some src` 表示源 CTA 的 RMW 写事件。这里的 `first` 可以是任意 CTA。

本例采用以下三个局部约束：

| 约束 | 检查内容 |
| --- | --- |
| `Earlier` | 非初始化读来源必须位于当前 RMW 之前，排除读自身或未来写。 |
| `NoSkipped` | 读来源和当前 RMW 写之间不能跳过另一次修改；若读初始化，则不能有更早的 RMW。 |
| `AtomicValueAgreement` | 读初始化时等于初值；读另一个 RMW 时，必须存在提供该值的实际写事件。 |

[source_first](Proof.lean#L113) 用 `Earlier` 证明第一个 RMW 只能读初始化，[ticket_first](Proof.lean#L130) 再代入 `I(counter)=0`：

$$
q_{\mathrm{first}}=0,\qquad
w_{\mathrm{first}}=q_{\mathrm{first}}+1=1.
$$

对另一个 CTA，若读初始化，`NoSkipped` 会与“已经有第一个 RMW”矛盾；非初始化来源又必须更早，所以 [source_other](Proof.lean#L119) 得到来源就是第一个 RMW。[ticket_other](Proof.lean#L140) 用实际写事件的值推出：

$$
q_{\mathrm{other}}=w_{\mathrm{first}}=1,\qquad
w_{\mathrm{other}}=2.
$$

[tickets_of_rules](Proof.lean#L157) 将结论整理为：

$$
(q_0,q_1)=(0,1)\ \lor\ (q_0,q_1)=(1,0).
$$

这个结论由约束推出，`Consistent` 中没有“ticket 等于 0、1”或最终输出等于常量的前提。该推导也不要求两个 relaxed RMW 之间建立跨 CTA 的因果顺序。

### 4.3 从 ticket 推出每个任务恰好被执行一次

代入控制流轨迹：取得 0 的 CTA 写 x=1，取得 1 的 CTA 写 y=2，其余分支不会被合法完成执行采用。

[x_write_member](Proof.lean#L212)、[y_write_member](Proof.lean#L225) 给出两个输出的实际写事件。[write_cases](Proof.lean#L186) 枚举全部可能写地址和值；结合 `Pre.separated`，[x_value_unique](Proof.lean#L238)、[y_value_unique](Proof.lean#L246) 分别证明 x、y 地址上的写值唯一。

### 4.4 证明最终内存

对 x、y，`OutputObservation` 将唯一写值传给完成后的观测，得到 x=1、y=2。

counter 被写入两次，不能使用“唯一写值”来证明结果。`CounterObservation` 要求观测 counter 的 coherence 最后一次 RMW 的实际写值；第 4.2 节已证明它为 2。因此 [kernel_correct](Proof.lean#L254) 得到全部后置条件。

观察约束引用的是事件及其顺序，而不是直接假定观测值为 2。这个完成观测规则是本例采用的单元级规格；尚未从完整 PTX 模型中的 API 同步、causality 和值一致性形式化推导它，详见 [PAPER_AUDIT.md](PAPER_AUDIT.md)。

## 5. 存在性、两种任务顺序和其他性质

[witness](Proof.lean#L273) 对任意 `first` 构造：该 CTA 的 oracle 返回 0，另一 CTA 返回 1；两个 CTA 都运行 15 步；最终内存在三个单元写入对应结果，其余地址保持初值。

[witness_consistent](Proof.lean#L292) 分别检查所选 rf、原子顺序、读值来源和最终观测，[witness_complete](Proof.lean#L281) 检查两个 CTA 都已退出。[completed_execution_exists](Proof.lean#L351) 给出每个满足 Pre 的启动都有合法完成候选执行。

[both_orders_possible](Proof.lean#L355) 对任意 `first` 成立，所以两种任务领取顺序都可以构造，没有把固定 CTA 与固定任务绑定。

[demo_pre](Proof.lean#L366) 检查具体布局 counter=4096、x=8192、y=12288，初始内存全为 0；[demo_execution_exists](Proof.lean#L373) 将这个布局与正确性、存在性连接起来。

另外：

- [kernel_frame](Proof.lean#L379)：三个单元之外的内存保持初值。
- [duplicate_tickets_rejected](Proof.lean#L392)：任意一致、完成执行中，两个 CTA 的 ticket 不同。

## 6. 本例的模型边界与检查

所有专用类型、PC 语义、RMW 约束、规约和证明均在本目录；`Common` 沿用的只有通用函数更新 `put`。专用解码器复用公共开源语法 parser，并解析分支标签；CFG 检查要求分支前向且所有路径上的寄存器读取已初始化。

检查命令在 hina 项目根目录执行：

```bash
bash scripts/check.sh
```

本例采用单元级约束，独立重建了论文实例的证明依赖，未复现作者的完整字节级 PTX 内存模型，也没有证明这些局部约束与完整 PTX 之间的精化关系。对三个分离、对齐 u32 单元，采用 RMW 顺序/读来源及完成观测规则作为本例形式化的规格；它们仍需人工审核。原子性和 SC-per-location 参照 [NVIDIA Atomicity](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#axioms-atomicity) 与 [SC-per-location](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#axioms-sc-per-location) 的相关要求。

Python 翻译器正确性未被 Lean 证明；本实例未进行 ptxas 汇编或 GPU 实机测试。

## 7. 与论文结果的一致性核验

详细的逐项对照、独立执行检查和模型缺口见 [PAPER_AUDIT.md](PAPER_AUDIT.md)，机器可复核结果见 [paper_audit.json](paper_audit.json)。

本例新增 `result_set_exact` 与 `ticket_result_set_exact`，分别证明本模型下输出集合恰好为 {(1,2,2)}，ticket 次序集合恰好为 {(0,1),(1,0)}。它们结合了普遍正确性与存在性，避免只证明一个没有合法执行的模型。

独立 PTX 执行器对三组具体输出初值分别遍历 309036 条顺序一致的完整指令调度，输出均为 (1,2,2)；写值错误、分支错误及故意拆分 RMW 的对照能被检出。这是有限具体启动的交叉检查，不替代完整 PTX 弱内存语义证明。

`Proof.lean` 还包含 `removing_atomicity_admits_wrong_result` 和 `removing_counter_observation_admits_stale_result`：分别证明删去 NoSkipped 或 CounterObservation 后会出现错误候选执行。它们验证本模型中约束的作用，尚未验证这些约束由完整 PTX 推出。

**当前结论是程序主体和功能结果与论文一致，受限单元模型下的证明已检查；尚不能声称完整复现论文的形式化语义。** 后续核心工作是定义从完整字节级执行到本例执行的投影，并证明允许执行集合的包含关系和最终观测保持。


### PTX 原样语法树

本目录的 [Ptx.lean](Ptx.lean) 由 kernel.ptx 自动导出，保留原始声明、作用域、谓词、opcode 和操作数拼写，并记录源文件 SHA-256。修改 PTX 后，公共 source audit 会拒绝陈旧的语法树；生成工具位于 Frontend/export_source.py，命名空间为 Kernels.SimpleMegakernel.Source。生成的语法树与本例的 PTX、规约、证明放在同一个目录。

这只完成了源码绑定。当前 Proof.lean 的历史局部模型证明并未因此变成完整 PTX 模型证明；公共解释器解码、完整 Consistent 下的正确性与构造性存在性迁移仍未完成。


### 统一公共模型迁移进度

新增 UnifiedKernel.lean 和 UnifiedProof.lean，仍使用本目录 kernel.ptx 与 Ptx.lean。
启动配置为两个 CTA、每 CTA 一个线程；PTX 的 reqntid 1,1,1 保持不变。
三个 ld.param 是实际参数区字节读取；counter/x/y 指针未作为寄存器初值注入。
Pre 指定非环绕、对齐、互不相交的 4 字节分配、参数区初值及 counter=0；
x/y 和其余初始内存保持任意。Post 要求 counter=2、x=1、y=2。
源码解码、ABI 参数槽位对应、基础统一准入、Pre 可满足性和实际参数读取前缀已经局部检查。
全称正确性和共同一致性非空洞性尚未完成；原 Kernel.lean/Proof.lean 仍是历史局部模型。

接下来从公共原子求值器提取实际 RMW 事件，证明所有完成分支的轨迹；
再从公共字节 RF/CO、Atomicity 和 SC-per-location 推出票号，而非假定先后或正确 ticket。


### SimpleMegakernel：实际原子事件与所有完成分支

Common/PTX/AtomicDataRules.lean 从成功 evalAtomic 提取实际旧值、操作数、替换值、newValue、
读写编码、实际 makeMemoryAccess 结果、状态空间与属性守卫、RMW 形状和下一状态；
反向定理证明这些事实重建同一次公共求值。它不假定原子读源、ticket 数值或跨线程顺序。

SimpleMegakernel/UnifiedProof.lean 据此证明任意完成执行的参数 + RMW 前缀。
完整轨迹归约逐一处理 ticket=0 的 JOB_X、ticket=1 的 JOB_Y 和其他 ticket 的无任务退出路径。
每条写入均来自真实成功的公共 store 构造；失败访存不能在 Complete 执行中被跳过。
steps 仍量化任意 Nat，10/11 条指令的路径只用于证明完成状态后的吸收性质，
并未将执行候选限制在固定步数集合。

目前尚未由统一内存公理排除非法 ticket 组合，也未证明 SimpleMegakernel 的 Post 或共同非空洞性。
这些是接下来的实际依赖；TwoThreadAdd 已完成的闭环与全部异步实现/验证保持不变。


### RMW 通信修正与 Megakernel 内存约束（待本轮完整回归）

任意完成执行的全部读写事件已从真实轨迹分类，参数读取和值恢复、对齐访存的
noMixedSizeRace 以及 Observer 的退出/API 因果路径均接入统一公共图。
tickets_of_co 根据共同 CandidateConstraints 推出：若两个实际 RMW 在 byte 0 上按
co 排序，其旧值依次为 0、1；尚未用它完成最终 Post 和共同非空洞性，迁移数量仍为 1。

构造合法 RMW 见证时发现公共通信关系中的表示错误：当前一个原子操作含读、写两个 facet，
raw fr = rf⁻¹;co 因此含合法的内部 read→write 边。将它折叠为操作身份的自环会错误拒绝
读取初始化的 RMW。Common/PTX/Communication.lean 保留 raw fr，以 facetCommunication
记录原关系，在操作级 communication 中仅排除内部 FR；自身 RF 和自身 CO 不排除。
communication_iff_facets_of_separate 证明对读写分离、关系端点合法的图新旧关系完全相同。
已有异步协议和求值定义不变；其回归仅调整 FR 假设的解包形式，所有原定理保留。
Tests/MemoryModel/RMWCommunication.lean 使用真实 4 字节 GPU relaxed 原子访存形状，
检查合法内部 FR 保留、SC 可满足，以及自身写 RF 仍被禁止。

此处是针对合并 RMW 表示的语义修正，不是论文级语义对应认证；
一般 split-facet 模型精化和其他公共机制复核仍待完成。
依据：
[NVIDIA PTX 9.4 §8.9.7/§8.10.3/§8.10.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#communication-order)
及 [Lustig 等 ASPLOS 2019 §3.5.3](https://d1qx31qr3h6wln.cloudfront.net/publications/ASPLOS_2019_PTXMemoryModel.pdf)。


本轮完整隔离检查于 2026-12-02T12:03:33Z 通过：保留的全部异步回归、RMW 通信回归、统一模型和四份历史/迁移证明文件均重新检查。TwoThreadAdd 闭环在修正模型下保持成立，迁移名单仍只有该 Kernel。SimpleMegakernel 的 Post 与非空洞性尚未纳入本轮检查。


### SimpleMegakernel 统一基础模型闭环（完整回归待确认）

UnifiedProof.universal_correctness 量化任意满足 Pre 的参数与总初始内存、任意公共
MachineProfile、任意有限步数/oracle 的完成执行、任意合法观察域和统一 Consistent：
首先从真实 ld.param 与字节公理恢复指针，从全部完成路径提取 RMW 和实际任务写入；
再由共用 RF/CO、SC-per-location、RMW Atomicity 推出票号恰为 (0,1) 或 (1,0)。
counter 的所有字节采用同一 CO 方向，最终 Observer 通过退出/API 同步和普通因果/值规则
读取最后的 2；x/y 则由票号唯一性与实际程序点唯一性分别得到唯一写入 1、2。

joint_nonvacuity 对每个满足 Pre 的启动构造真实的参数读取、RMW、分支和写回执行，
两个线程都运行 11 步（较早退出的路径由退出吸收性延长）。它在同一个 ObservedExecution
和同一个 relationWitness 上证明全部 CandidateConstraints，包括所有协议字段；
非空洞性不依赖最终 Post 作为假设。co 仅按同一物理字节的实际修改构造部分序，
没有使用全局 SC 执行调度来替代 PTX 允许执行。

pre_satisfiable 继续提供独立的合法参数/初始内存实例。原 Kernel.lean/Proof.lean
保留为历史局部模型，本次闭环使用 UnifiedKernel.lean/UnifiedProof.lean 与公共模型。
此时局部检查已通过，正式迁移名单在完整隔离回归通过后才更新；
完整论文机制覆盖和 PTX 语义对应认证仍未完成。


完整隔离回归于 2026-12-02T12:35:40.185764+00:00 通过。TwoThreadAdd 与 SimpleMegakernel 在当前统一基础模型下均已完成全称正确性、逐 Pre 的共同非空洞性及 Pre 可满足性，正式迁移数量现为 2。此结论不等于完成论文全部 PTX 指令/协议、应用及语义对应认证。
