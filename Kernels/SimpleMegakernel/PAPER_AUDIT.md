# SimpleMegakernel 与论文的一致性核验

核验对象是论文 [v1 §4.2](https://arxiv.org/html/2611.04447v1#S4.SS2) 的 simple megakernel，以及本目录保存的 PTX、Lean 模型和证明。

**结论：程序主体、任务分配结果和最终输出与论文一致；本仓库证明的是本例单元级模型下的这些性质。尚未证明该模型覆盖论文完整 PTX 模型允许的全部执行，所以当前是受限模型下的独立重建，不能据此声称完整复现了论文的形式化语义。**

## 1. 逐项对照

| 对照项 | 论文中的内容 | 本仓库的实现与证据 | 核验结论 |
| --- | --- | --- | --- |
| 启动配置 | 两个 CTA，每个 CTA 一个线程 | `Tid := Fin 2`；PTX 声明每个 CTA 一个线程 | 一致；网格大小由本例模型固定 |
| 数据及前置条件 | 分离的 counter、x、y 三个全局 u32 单元，counter 初值为 0 | `Pre` 编码对齐、地址范围、不别名及 counter_zero；x、y 初值任意 | 计算范围一致；实际分配有效性仍是调用侧条件 |
| 程序主体 | 原子取号，按返回值分支，分别写 x=1 和 y=2 | 从论文 HTML 自动提取主体，解析成 AST，归一化标签后逐指令比较 | 12 条主体指令完全匹配，保留 opcode 限定符、寄存器、谓词、立即数和分支目标 |
| 参数加载 | 展示代码假定三个地址已在 rd0–rd2 中 | 本仓库额外写了 3 条 ld.param.u64 | 明确的封装差异；不是作者原始完整入口的逐字复用 |
| 线程执行 | oracle 驱动单线程语义，随后检查一致性 | 真实 PC、谓词分支及 RMW/store 事件；任意 oracle 均保留 | 方法对应；不等于两份解释器已证明等价 |
| 原子返回值 | 两个 CTA 的 ticket 为 0、1，次序不固定 | [ticket_result_set_exact](Proof.lean#L417) | 在本模型中，ticket 集合精确一致，且两种次序均可构造 |
| 分支与输出 | 两个任务各执行一次，观测结果为 (1,2,2) | [complete_events](Proof.lean#L75)、[kernel_correct](Proof.lean#L254)、[result_set_exact](Proof.lean#L403) | 在本模型中结果一致；不是仅检查单个运行 |
| 非空性 | 每个合规启动都有一致且完成的执行，并给出具体启动 | [completed_execution_exists](Proof.lean#L351)、[both_orders_possible](Proof.lean#L355)、[demo_execution_exists](Proof.lean#L373) | 对应结果已经证明，排除了没有合法完成执行造成的空真 |
| 内存约束 | 字节级 rf/co，SC-per-location、Atomicity、Causality，以及 race/taint 等条件 | Earlier、NoSkipped、AtomicValueAgreement、CounterObservation 等单元级规则 | **尚缺完整语义到本例规则的形式化推导** |
| 证明检查 | 论文报告使用 Lean 4.35.0 与 Mathlib，无 sorry/自定义 axiom | 同版本 Lean；本例只需标准库。统一检查打印的定理依赖均为 propext、Quot.sound | 机器检查成立；依赖少不代表语义覆盖更广 |
| GPU 测试 | 论文报告在 H100/B200 上测试应用实例 | 本仓库尚无 ptxas 汇编或实机记录 | 未复现这部分证据 |

论文报告完整入口为 15 条指令、876 行证明。本仓库入口也有 15 条指令，但其中 3 条是自行添加的地址加载。**指令总数相同不能证明封装相同；证明行数也不能用来衡量两份证明是否等价。** 我们没有与作者原始 Lean 工程逐文件比对。

## 2. 在 Lean 中检查“结果集合恰好相同”

原有正确性定理给出单向性质：

$$
\operatorname{Pre}(p,I)\land\operatorname{Consistent}(p,I,e)
\land\operatorname{Complete}(p,e)
\Rightarrow\operatorname{Post}(p,\operatorname{observe}(e)).
$$

新增 [result_set_exact](Proof.lean#L403) 将正确性和存在性合起来，对任意满足 Pre 的布局和初始内存证明：

$$
\{(M(x),M(y),M(c))\mid e\text{ 一致且完成},\ M=\operatorname{observe}(e)\}
=\{(1,2,2)\}.
$$

[ticket_result_set_exact](Proof.lean#L417) 同样证明：

$$
\{(q_0,q_1)\mid e\text{ 一致且完成}\}
=\{(0,1),(1,0)\}.
$$

因此，既排除了额外的输出，也证明了目标结果和两种领取次序确实可以发生。这两个集合的量化范围都是 **Kernel.lean 定义的本例模型**。

## 3. 独立执行检查

[audit.py](audit.py) 直接解释 `kernel.ptx` 的语法 AST，不调用本例 Lean 生成适配器的解码逻辑，也不调用 Lean 的 step/run。它使用真实共享 counter，在顺序一致的指令交错语义下遍历两个 CTA 的全部调度；原子加法在其中是不可分割的一步。

该检查与 Lean 证明共享通用语法 parser，因此不能检出所有共同的解析错误。它也没有枚举完整 PTX 弱内存模型的执行。

固定布局 counter=4096、x=8192、y=12288，counter 初值为 0：

| 初始 (x,y) | 可达状态 | 完成指令调度数 | 最终 (x,y,counter) | ticket 次序 |
| --- | ---: | ---: | --- | --- |
| (0,0) | 184 | 309036 | 仅 (1,2,2) | (0,1)、(1,0) |
| (4294967295,305419896) | 184 | 309036 | 仅 (1,2,2) | (0,1)、(1,0) |
| (1,2) | 184 | 309036 | 仅 (1,2,2) | (0,1)、(1,0) |

每组有 330 条状态转移、两个完整终态。两个终态保留了不同 CTA 的 ticket 和寄存器状态；它们的输出内存相同。**309036 是调度路径数，不是独立输入数或状态数。**

调度数还通过独立组合计数交叉检查。先取号的 CTA 在第 4 条动态指令执行原子操作；在此之前另一 CTA 可执行 k 条地址加载，k∈{0,1,2,3}。此后两个 CTA 分别剩余 6 和 11−k 步：

$$
2\sum_{k=0}^{3}\binom{3+k}{k}\binom{17-k}{6}=309036.
$$

没有按照预期输出筛选执行。只有枚举结束后，才比较完整结果集合。任一检查失败、枚举超出状态上限、报告哈希过期，都会返回失败。

## 4. 故意引入错误，检查工具能否发现

Python 检查在内存中生成错误版本，不修改保存的原程序：

| 对照 | 故意改变什么 | 检出的错误结果 |
| --- | --- | --- |
| 写值错误 | 把 x 分支的 mov 1 改为 mov 2 | (2,2,2) |
| 分支错误 | 把第二次 ticket==1 改为 ticket==2 | (1,0,2)，y 没有被写入 |
| 原子语义消融 | 故意把 RMW 拆成可交错的读、写两步 | 可出现重复 ticket (0,0)，输出 (1,0,1) |

最后一项改变了执行器的原子语义，**不是原始 atomic PTX 的合法反例**；它用于检查“不丢失更新”是否依赖原子性。

Lean 还验证了两项更直接的模型约束消融，代码仍集中在 [Proof.lean](Proof.lean)：

- [removing_atomicity_admits_wrong_result](Proof.lean#L487)：仅从原子顺序规则中删去 NoSkipped，保留 Earlier、读值一致性和两类观测规则，可构造两个 ticket 均为 0、输出为 (1,0,1) 的完成候选执行。
- [removing_counter_observation_admits_stale_result](Proof.lean#L562)：保留原子顺序、读值一致性及 OutputObservation，仅删去 CounterObservation，可构造 ticket 为 (0,1) 但观测 counter=1 的完成候选执行。

这说明这些规则确实影响结论；**它没有证明这些规则由完整 PTX 公理推出**。尤其是 CounterObservation 虽然引用最后事件的写值而非直接写死常量 2，仍然需要补上从 API 同步、Causality 和 Value Agreement 推导该规则的桥梁。

## 5. 可信度的边界与下一步

令 A 表示论文完整模型允许的一致、完成执行，B 表示本仓库模型允许的一致、完成执行。要把本仓库的正确性定理用于论文模型，至少需要定义执行投影 π，并证明：

$$
\pi(A)\subseteq B,\qquad
\operatorname{Obs}_{A}(a)=\operatorname{Obs}_{B}(\pi(a)).
$$

然后才能由“B 中所有执行满足 Post”推得“A 中所有执行满足 Post”。目前没有这个包含关系证明；本例规则可能在某处比完整 PTX 更强，从而排除了本应考虑的执行。单纯得到同样的最终常量不能排除这一风险。

缺少的具体工作是：

1. 给出字节级事件、初始化、rf/co、原子操作和完成 observer 到三个 u32 单元的映射。
2. 在本例访问范围和 launch 前提下证明无 mixed-size race，以及相关读取不受 taint 放宽影响。
3. 从完整的 SC-per-location 和 Atomicity 推导 Earlier/NoSkipped 与读值来源规则。
4. 从 API 同步后的 observer、Causality 和 Value Agreement 推导两类观测规则，并证明观测保持。
5. 将这些引理与当前 kernel_correct 组合；如取得作者原始工程，再进行定义和定理的直接比对。

其中第 3、4 项是当前最核心的缺口。实机测试可补充实现证据，但不能替代该语义包含关系证明。

## 6. 如何重跑与核验记录

全部命令在 **hina 项目根目录**运行，继续使用项目内隔离环境：

```bash
# 本地固定参考下，重做 PTX 比对、交错枚举、错误对照和证据哈希检查
bash scripts/run.sh python -I Kernels/SimpleMegakernel/audit.py --check

# 重新下载指定 v1，检查源 HTML 哈希及提取出的指令
bash scripts/run.sh python -I Kernels/SimpleMegakernel/audit.py --refresh-paper --check

# 完整入口：源码审计、前端检查、本例审计、模型构建、全部 Lean 证明
bash scripts/check.sh
```

证据文件：

- [paper_reference.json](paper_reference.json)：固定论文版本、HTML SHA256、提取的 12 条指令及人工审核的声明；声明摘录不是自动证明。
- [paper_audit.json](paper_audit.json)：完整枚举统计、错误对照结果、组合计数及 PTX/Lean/parser/检查器源码哈希。
- [validation.json](../../validation.json)：本次完整入口的检查状态、定理依赖和源码哈希。

初次固定的论文 HTML SHA256 为 `e6ca0dd4d3048546355f2fcaee13be067bb095597a75cd62c8381b51c77c85db`。默认检查不下载、不重写参考和报告；源码改变会导致哈希核验失败。审核改变后，可显式使用 `audit.py --write-report` 更新报告，再重跑完整检查。

hina 上曾观察到工具链在启动阶段卡顿，连 `lean --version` 也受影响。在项目子进程中设置 `MIMALLOC_ARENA_EAGER_COMMIT=0` 后恢复，旧证明与新增证明均重新检查。该设置写入 scripts/env.sh，不修改全局环境、工具链二进制或证明规则。
