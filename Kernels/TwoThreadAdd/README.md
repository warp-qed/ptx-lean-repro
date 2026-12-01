# 双线程加法：从 PTX 到证明

两个线程编号分别是 0、1。线程 0 计算 C[0]，线程 1 计算 C[1]：

```text
C[0] = A[0] + B[0]
C[1] = A[1] + B[1]
```

每个元素都是 u32；加法按模 2^32 计算。例如 0xffffffff + 1 = 0。它既不是两个线程竞争执行 counter++，也没有需要 barrier 的跨线程数据传递。

## 1. 先说明要证明什么：Kernel.lean

启动条件是一个 CTA，恰好两个线程（x=2，y=z=1），没有其他 CTA、host 或 kernel 并发修改这些地址。PTX 的 .reqntid 固定块尺寸；“仅一个 CTA”是模型的启动范围。

`Pre` 要求三个基地址是 64 位指针；六个元素地址按 4 字节对齐且互不重叠；初始内存对应 A、B 两组任意 u32 值。输入不是固定测试数组。

`Post` 要求最终内存中，对每个 t∈{0,1}：

```text
final[C_base + 4*t] = A[t] + B[t]  (mod 2^32)
```

指针加法也精确按模 2^64 计算，定义见 Kernel.lean 中的 address；上式省略了这个取模。

## 2. 每条线程究竟执行了什么：Proof.lean 的 full_events

加载两个输入之前，单线程还不知道会读到什么，因此用 oracle o 暂时代替读返回值。展开 13 条指令后：

```text
read(A[t], o(0))
read(B[t], o(1))
write(C[t], o(0) + o(1))
```

`full_events` 证明这个轨迹确实由指令语义计算出来，并非在 Post 中直接假定。状态还包含寄存器、程序计数器和 oracle 查询编号。

本片段没有跳转：run 用列表前缀表示执行步数；Complete 要求两线程均已执行 ret。执行超过程序长度不再增加指令，因此长度内的步数覆盖此直线片段的所有前缀。

## 3. 为什么 oracle 最终只能给出正确输入

仅有线程轨迹还不够。候选执行可以让 oracle 随意回答，必须用 Consistent 排除不合法读值。

当前片段只施加必要的保守约束：
- 每次读值来自初始内存，或者来自候选事件中同地址的某次写。
- 完成后的结果观测必须看到唯一写入值；没有写入的地址保留初始值。
- 同地址冲突写的观测没有被这一版模型约束；本例用 Pre 排除了这种情况。

`no_input_write` 用地址分离证明没有事件写 A、B。于是读只能来自初始内存：
`oracle_a` 得到 o_t(0)=A[t]，`oracle_b` 得到 o_t(1)=B[t]。

这是针对本例的较宽松事件模型，不是已经实现论文全部的 rf/co/sw/sc 关系和一致性公理。尤其不应拿它证明依赖同步或读写竞争的 kernel。

## 4. 为什么结果观测一定读到和

`output_member` 证明每个输出位置有对应写事件；
`output_unique` 通过地址分离证明该位置只有这条线程的写值。
ObserverOK 因而得到：

```text
observe(e)[C[t]] = o_t(0) + o_t(1) = A[t] + B[t]
```

`kernel_correct` 将这些引理组合起来，量化任意满足 Pre 的输入、地址和任意合法完成候选执行。

## 5. 为什么这个结论没有“空成立”

只有“合法完成执行都正确”还不够：若约束错误地排除了全部执行，这个命题也会成立。

`witness` 主动构造一个候选执行：两个 oracle 返回各自真实输入，各运行 13 步，最终内存写入两个正确和。接着：
- witness_complete：两个线程确实退出。
- witness_consistent：构造的执行满足读来源和观测约束。
- completed_execution_exists：任意满足 Pre 的输入至少存在一个合法完成执行。

这不是对任意调度的终止性证明；它证明的是存在性。

## 检查和可信边界

运行 `bash scripts/check.sh`。Proof.lean 末尾用 #print axioms 展示核心定理的依赖；不使用 sorry、admit 或自定义逻辑公理。

内存以对齐 u32 单元建模，未实现字节级重叠、多 GPU、浮点、原子、同步、弱内存全公理或异步操作。外部输入地址的实际分配有效性仍由调用方保证。该版本没有汇编 PTX 或运行 GPU，Lean 证明不依赖 GPU 型号。

## 6. 前置条件是否真的可满足

`demoParams` 取 A、B、C 的基地址为 4096、8192、12288；`demo_pre` 对任意两组输入值证明这六个地址满足 Pre，而不是把“地址合法”当作未经检查的事实。
`demo_execution_exists` 把这个具体布局与前面的存在性和正确性定理连接起来：对任意输入值，存在一个合法完成执行，且输出满足 Post。

另外，`kernel_frame` 证明输出以外的内存保持不变；`wrong_input_rejected` 证明在合法布局下，读错输入的 oracle 不能满足 Consistent。

## 文件归属

本例的 Word=u32、Tid=Fin 2、A/B/C 参数和地址、指令类型与 step/run、双线程 Execution、ReadSource/ObserverOK、Consistent/Complete/observe 均在本目录的 Kernel.lean 中。它们包含本例特化假设，不作为所有 kernel 通用的框架。

本例的专用解码器和前端测试也在本目录。公共 Frontend 只提供开源语法 parser 和通用源码审计。Common 只提供多种值类型都可使用的函数更新操作 put。
