# TwoThreadAdd：两个线程各完成一次 u32 加法

> 状态：本目录现有证明使用历史局部模型，不计入完整论文模型的复现完成。新通用模型正在 Common/PTX/ 中重建，尚未迁移本 kernel。见 [模型实施记录](../../MODEL_IMPLEMENTATION.md)。

## 1. 计算、线程与地址

线程 `t=0` 负责 `C[0]`，线程 `t=1` 负责 `C[1]`。两条线程各读两个输入、写一个输出：

$$
C[t]=(A[t]+B[t])\bmod 2^{32},\qquad t\in\{0,1\}.
$$

对应的计算可以写成：

```python
for t in (0, 1):  # 两个循环体分别由两个 GPU 线程执行
    C[t] = (A[t] + B[t]) & 0xffffffff
```

每个元素占 4 字节。记线程 `t` 的三个元素地址为：

$$
\alpha_t=(p.a+4t)\bmod 2^{64},\quad
\beta_t=(p.b+4t)\bmod 2^{64},\quad
\gamma_t=(p.c+4t)\bmod 2^{64}.
$$

| 线程 | 读地址 | 写地址 |
| --- | --- | --- |
| 0 | `α₀ = p.a`、`β₀ = p.b` | `γ₀ = p.c` |
| 1 | `α₁ = (p.a + 4) mod 2⁶⁴`、`β₁ = (p.b + 4) mod 2⁶⁴` | `γ₁ = (p.c + 4) mod 2⁶⁴` |

本例固定为一个 CTA、两个线程，PTX 以 `.reqntid 2, 1, 1` 声明块尺寸；模型的 `Tid := Fin 2` 固定了这两条线程的范围。“仅启动一个 CTA”属于本例建模范围，`.reqntid` 本身只规定块尺寸。

在下述地址分离条件下，两条线程互不传递数据，也不写同一个位置，因此实现中没有原子操作或 barrier。它计算的是长度为 2 的逐元素和，不是两个线程共同更新一个计数器。

## 2. PTX 怎样实现这个计算

完整程序见 [kernel.ptx](kernel.ptx)，共 13 条指令：

| 指令阶段 | 执行结果 |
| --- | --- |
| 三条 `ld.param.u64` | `%rd1/%rd2/%rd3` 分别取得 A/B/C 的基地址。 |
| `mov.u32 %r0, %tid.x` | `%r0 = t`。 |
| `mul.wide.u32 %rd4, %r0, 4` | `%rd4 = 4t`。 |
| 三条 `add.u64` | `%rd5/%rd6/%rd7` 分别得到 `α_t/β_t/γ_t`，指针加法按模 `2^64` 计算。 |
| 两条 `ld.global.u32` | `%r1/%r2` 取得两个输入值。 |
| `add.u32 %r3, %r1, %r2` | 计算 32 位模加法。 |
| `st.global.u32 [%rd7], %r3` | 把结果写到本线程负责的输出元素。 |
| `ret` | 线程退出。 |

最后的读、加、写指令为：

```ptx
ld.global.u32 %r1, [%rd5];
ld.global.u32 %r2, [%rd6];
add.u32 %r3, %r1, %r2;
st.global.u32 [%rd7], %r3;
ret;
```

`Kernel.lean` 中的 [program](Kernel.lean#L116) 与该 PTX 对应。`export_kernel.py` 核对的是这个程序区，`Pre/Post` 为手写规约。

## 3. 规约：哪些输入与布局在证明范围内

记初始内存为 `I`，输入值为 `a t`、`b t`。它们都是任意 `BitVec 32`，不限定为测试常量。

[Pre](Kernel.lean#L135) 包含五个字段：

| 字段 | 要求 | 在本例证明中的作用 |
| --- | --- | --- |
| `pointerBounds` | 三个基地址均小于 `2^64`。 | 限定 PTX 指针参数的取值范围。 |
| `aligned` | 六个元素地址都按 4 字节对齐。 | 对应本例按对齐 u32 单元建模的范围。 |
| `separated` | 两个元素地址相同，当且仅当它们属于同一缓冲区、同一线程索引。 | 排除输入被输出覆盖及两线程写地址重合。代码编码的是“地址相同 ⇒ 缓冲区和索引相同”，反向由相同参数直接成立。 |
| `inputA` | `I(α_t) = a t`。 | 连接 A 的初始内存与输入规约。 |
| `inputB` | `I(β_t) = b t`。 | 连接 B 的初始内存与输入规约。 |

C 的初值不受限制。[Post](Kernel.lean#L142) 是：

```lean
def Post (p : Params) (a b : Tid → Word) (final : Mem) : Prop :=
  ∀ t, final (address p .c t) = a t + b t
```

这里 `Word = BitVec 32`，所以右侧已经是模 `2^32` 的加法。目标是对任意满足 `Pre` 的输入与布局，证明任意一致、完成的候选执行 `e` 都有：

$$
\operatorname{observe}(e)(\gamma_t)=a_t+b_t.
$$

实际地址已经分配、调用期间没有外部并发修改，仍是将此模型应用到真实启动时调用侧需要保证的条件；它们没有被实现成 Lean 的内存分配或并发环境验证。

## 4. 证明过程

### 4.1 先确定每条完成线程的实际事件

设线程 `t` 的 oracle 为 `o_t`。[full_events](Proof.lean#L10) 展开 13 条指令，得到精确轨迹：

```lean
def expectedTrace (p : Params) (t : Tid) (o : Oracle) : List Event :=
  [.read (address p .a t) (o 0),
   .read (address p .b t) (o 1),
   .write (address p .c t) (o 0 + o 1)]
```

即：

$$
E_t=[
R(\alpha_t,o_t(0)),\
R(\beta_t,o_t(1)),\
W(\gamma_t,o_t(0)+o_t(1))
].
$$

[exited_steps](Proof.lean#L19) 排除执行 0 至 12 步就已退出的情况：在本例候选执行的步数范围内，`Complete` 强制每条线程走到第 13 步。[complete_events](Proof.lean#L30) 因而把任意完成执行的线程历史化为上面的轨迹，[all_events](Proof.lean#L36) 再得到 `E = E_0 ++ E_1`。

此后关于读写事件的推理都基于从 `step/run` 推出的轨迹。

### 4.2 列出所有可能的写，排除对输入的修改

[write_cases](Proof.lean#L42) 表明，`E` 中任意写事件只能是：

$$
W(\gamma_0,o_0(0)+o_0(1))
\quad\text{或}\quad
W(\gamma_1,o_1(0)+o_1(1)).
$$

若其中某次写命中了 `α_t`，就会有 `α_t = γ_s`。`Pre.separated` 将推出缓冲区 A 与 C 相同，矛盾。命中 `β_t` 的情况同理。

[no_input_write](Proof.lean#L49) 由此证明：两个输入缓冲区的元素地址上，没有任何写事件。

### 4.3 用一致性确定两次加载的值

[read_a_member](Proof.lean#L58) 与 [read_b_member](Proof.lean#L65) 先确认这两次读确实属于 `E`。在当前局部模型中，`Consistent` 要求每次读值满足 `ReadSource`：来自初始内存，或来自同地址的写事件。

上一节已排除后一种可能，所以：

$$
o_t(0)=I(\alpha_t)=a_t,\qquad
o_t(1)=I(\beta_t)=b_t.
$$

对应的引理为 [oracle_a](Proof.lean#L72)、[oracle_b](Proof.lean#L80)。例如 `oracle_a` 的关键证明是：

```lean
  rcases hc.1 _ _ (read_a_member p e he t) with hr | hw
  · exact hr.trans (hp.inputA t)
  · exact False.elim (no_input_write p initial a b hp e he .a (by decide) t _ hw)
```

第一分支把初始内存值改写成输入 `a t`；第二分支用“输入地址没有写事件”排除另一种读来源。

### 4.4 确定每个输出地址的写值，再推出最终结果

[output_member](Proof.lean#L88) 给出线程 `t` 对 `γ_t` 的写事件。[output_unique](Proof.lean#L95) 再证明这个地址上的写值唯一：

若另一条线程 `s` 的写也命中 `γ_t`，则 `γ_s = γ_t`；由 `Pre.separated` 得到 `s=t`。因此该地址的写值只能是 `o_t(0)+o_t(1)`。

将这个唯一写值交给 `ObserverOK` 的输出约束，再代入上一节的读值结论：

$$
\operatorname{observe}(e)(\gamma_t)
=o_t(0)+o_t(1)
=a_t+b_t.
$$

[kernel_correct](Proof.lean#L107) 的组合代码为：

```lean
  intro t
  have ho := hc.2.1 _ _ (output_member p e he t)
    (fun v hv => output_unique p initial a b hp e he t v hv)
  change e.observed (address p .c t) = a t + b t
  rw [ho, oracle_a p initial a b hp e hc he t, oracle_b p initial a b hp e hc he t]
```

以上证明对 `t : Fin 2` 成立，因而同时覆盖两个输出元素。

### 4.5 构造一个合法完成执行

[witness](Proof.lean#L117) 选择：每条线程的第一次加载返回 `a t`，第二次加载返回 `b t`，运行 13 步；最终内存只在两个输出地址写入对应的和：

```lean
def witness (p : Params) (initial : Mem) (a b : Tid → Word) : Execution program where
  oracle := fun t k => if k = 0 then a t else b t
  steps := fun _ => ⟨13, by decide⟩
  observed := fun addr =>
    if addr = address p .c 0 then a 0 + b 0
    else if addr = address p .c 1 then a 1 + b 1
    else initial addr
```

[witness_complete](Proof.lean#L125) 由 `full_exited` 得到两线程退出；[witness_consistent](Proof.lean#L130) 用 `inputA/inputB` 检查读来源，并用分离条件检查两个输出地址上的观测值。于是 [completed_execution_exists](Proof.lean#L161) 得到：

$$
\operatorname{Pre}(p,I,a,b)
\Longrightarrow
\exists e,\ \operatorname{Consistent}(e)\land\operatorname{Complete}(e).
$$

这里构造的是一个合法完成候选执行，没有证明所有 GPU 调度都会终止。

## 5. 具体布局与附加结论

[demoParams](Proof.lean#L172) 取三组基地址为 4096、8192、12288。六个元素的地址分别是：

| 缓冲区 | 元素 0 | 元素 1 |
| --- | --- | --- |
| A | 4096 | 4100 |
| B | 8192 | 8196 |
| C | 12288 | 12292 |

[demo_pre](Proof.lean#L179) 对任意输入 `a/b` 检查这个布局满足 `Pre`；[demo_execution_exists](Proof.lean#L221) 随后证明在该布局下，存在一致、完成且满足 `Post` 的执行。它把“满足 Pre 的输入有合法完成执行”落实到一组确实满足 Pre 的地址上。

[kernel_frame](Proof.lean#L203) 还证明所有非输出地址保持初值：

$$
(\forall t,\ x\ne\gamma_t)
\Longrightarrow
\operatorname{observe}(e)(x)=I(x).
$$

[wrong_input_rejected](Proof.lean#L214) 则给出：若某条完成线程的第一次加载值不等于 `a t`，在满足 `Pre` 的布局下，该候选执行不可能满足 `Consistent`。

## 6. 检查与本例模型范围

在 hina 的项目根目录运行 `bash scripts/check.sh`。最近一次已记录的检查见 [validation.json](../../validation.json)；四个报告定理 `kernel_correct`、`completed_execution_exists`、`demo_execution_exists`、`kernel_frame` 的依赖为 `propext`、`Quot.sound`，没有占位证明或自定义逻辑公理。

本例在 [Kernel.lean](Kernel.lean) 中采用对齐 u32 单元、两线程直线程序的局部模型。`ReadSource` 允许读值来自候选中的任意同地址写，`ObserverOK` 对存在不同写值的地址不限定最终值；本证明分别用“输入无人写”和“输出写值唯一”避开了这些情形。未实现完整 PTX 弱内存公理，也未证明该局部模型对完整 PTX ISA 的覆盖或精化关系。

Python 翻译器的正确性未被 Lean 证明；本例也尚未通过 ptxas 汇编或 A100 实机执行验证。所有本例特化定义、适配器和证明均保留在本目录。


### PTX 原样语法树

本目录的 [Ptx.lean](Ptx.lean) 由 kernel.ptx 自动导出，保留原始声明、作用域、谓词、opcode 和操作数拼写，并记录源文件 SHA-256。修改 PTX 后，公共 source audit 会拒绝陈旧的语法树；生成工具位于 Frontend/export_source.py，命名空间为 Kernels.TwoThreadAdd.Source。生成的语法树与本例的 PTX、规约、证明放在同一个目录。

这只完成了源码绑定。当前 Proof.lean 的历史局部模型证明并未因此变成完整 PTX 模型证明；公共解释器解码、完整 Consistent 下的正确性与构造性存在性迁移仍未完成。


## 公共模型迁移进行中

UnifiedKernel.lean/UnifiedProof.lean保留在本Kernel目录，复用同一kernel.ptx与Ptx.lean。
它们使用公共decoder、参数区、byte layout、step/run和统一Consistent入口，不使用上述历史局部ReadSource/ObserverOK。
目前已接通源码程序、参数声明推导的槽位、统一准入、任意输入Pre可满足性、
任意完成执行的真实参数读取前缀及事件进入同一全局图、后续地址运算。
全称输出正确性与联合完成一致性存在性尚未闭环，故本Kernel迁移仍不计完成。
历史Kernel.lean/Proof.lean保留供对照；其中定理不能替代公共模型迁移验收。


### 统一迁移：完成轨迹与参数值约束

TwoThreadAdd 的 UnifiedKernel/UnifiedProof 保留同一 PTX、真实 ld.param 字节读取和任意总初始内存。
已从任意 oracle、任意有限步数的完成执行提取完整 13 条指令轨迹；
输入读值仍由 oracle 产生，未预先设成期望值。实际生成的事件只有参数读取、普通 4 字节访存和线程起止。
证明参数区不存在执行写入；参数读取不受 taint 影响；
任意完成执行的普通访存均为对齐 4 字节区间，参数区与全局地址空间不同，
Observer 通过真实退出/API 同步收到所有实际写入，因此统一完整 cause 下不存在混合大小竞争。
随后用 SAME CandidateConstraints 的启用内存公理、初始参数字节和编码单射性，
推出任意统一 Consistent 且 Complete 执行的三个参数读取值符合 Pre。
参数正确性不是新定义、读值回调或执行候选的前置假设。

此阶段仍没有输入值/最终 Post 的全称定理，也没有逐 Pre 的共同一致性存在见证。
迁移完成数量保持 0；SimpleMegakernel 尚未迁移。异步实现和验证均保留，未新增异步程序。


### TwoThreadAdd 全称正确性（统一模型）

UnifiedProof.universal_correctness 量化任意 a、b、初始总内存、满足 Pre 的参数、
公共 MachineProfile、任意有限步数/oracle 的 ObservedExecution、任意合法观察域及共同一致性见证：

    Pre p initial a b →
      ∀ e : ObservedExecution (kernel p profile initial),
        Consistent e → e.execution.Complete → Post a b e.observe

从真实参数字节约束推出指针后，使用实际访存构造器及 Pre 的互不相交布局确定访问对象。
所有实际写入仅落在输出分配；输入读取无写源和 taint，故其 payload 必为 Pre 中的初值。
每个输出字节只有对应线程的一次写入；用程序点唯一性确定事件身份。
退出/API 完成边和完整公共 cause 给出该写入对 Observer 的可见性，
再由普通源/值/因果公理推出观察结果。没有将正确读值、最终状态或 Post 放进一致性定义。

Pre 可满足性已证明；此阶段共同一致性非空洞性仍在构造，迁移完成数保持 0。
Common/PTX/PlainEventRules.lean 是当前见证和随后 SimpleMegakernel 实际需要的共享引理：
从实际事件清单证明无扩展事件时原协议成立，不删除协议字段，也不改写原因果语义。


### TwoThreadAdd 迁移闭环（统一基础模型）

Kernels/TwoThreadAdd/UnifiedProof.lean 现包含三项独立义务：
universal_correctness（任意一致且完成执行满足 Post）、
joint_nonvacuity（每个满足 Pre 的启动均存在同图 Consistent 且 Complete 执行）、
pre_satisfiable（任意输入均有满足 Pre 的参数和初始内存）。
correctness_and_nonvacuity 将前两项在相同 Pre 下合并。

见证从真实公共求值器构造 13 条指令的执行与覆盖全部已分配全局字节的观测域；
读源只根据实际读取端点和物理字节所选写源构造。
co 是初始化到唯一实际字节写入的部分序，并非全局 SC 调度。
源/值、co 结构、原子性、SC-per-location 和因果规则均在同一完整图上证明；
硬件放置、事件身份、所有同步/集体/异步协议字段均保留。
未使用的扩展协议从实际无对应事件推得，未用 True 替换或跳过验证。

上述闭环采用当前统一基础准入范围，不等于论文完整 PTX 覆盖或硬件语义认证；
全部论文复现目标及尚缺复杂机制保持不变。完整回归通过前不更新正式迁移名单。


完整回归已于 2026-12-02T11:06:43.350675+00:00 通过，TwoThreadAdd 已计入统一基础模型迁移名单，当前完成数为 1。全论文覆盖与硬件语义对应仍未完成；SimpleMegakernel 继续迁移。
