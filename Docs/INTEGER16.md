# 16 位整数：声明值与物理计算精度

依据固定 [PTX ISA 9.4 §9.6.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#machine-specific-semantics-of-16-bit-code)，16 位声明不能自动等同于每一步都截断到 16 位。当前公共解释器表示窄计算、保留32位中间精度，以及32位算术中各16位输入和16位结果的独立规范化选择；它们是同一实现的静态执行参数。

## 表示和实际连接

[Arithmetic](../Common/PTX/Arithmetic.lean) 的 MachineProfile.integer16Execution 按静态 PC 给出 Integer16Execution 记录：是否采用32位 promoted 算术、三个16位数据操作数各自是否规范化、16位算术结果是否规范化。同一次启动所有线程、同一位置的所有循环迭代使用同一策略；该参数不接收数据、Oracle 或预期结果。

narrow 与 retain32 是当前两种基本预设；canonicalInputs32 将算术输入规范化到声明16位后，再保留32位结果；canonicalResult32 保留输入精度，但在算术结果处建立16位边界。记录也可只规范化第0、1或2个输入。输入和结果不再被迫同时截断。

[Machine](../Common/PTX/Machine.lean) 的 integer16ArithmeticWord 先按声明类型检查输入；启用输入规范化时，从实际逻辑16位值作符号/零扩展，忽略生产者额外高位。关闭时保留原 integer16Word 的物理字。integer16Result 独立控制算术写回：保留完整物理结果，或将低16位按指令 signed 标志重新扩展。逻辑寄存器仍是 bits16，物理 backing 仍是32位。

[Machine](../Common/PTX/Machine.lean) 保留声明的 Scalar.bits 16，同时以 integer16Backing 保存额外物理位。令逻辑值为 l、物理字为 w，则写入保留结果时：

```text
registers[dst]       = bits16(low16(w))
integer16Backing[dst] = some(w)
```

16 位操作先完成原有逻辑类型检查，再按指令策略读取物理字或逻辑值。move/select、整数一元/二元、比较、移位及乘加已连接；wide 结果仍按声明写入 32 位。显式整数 cvt 从声明位宽的值计算并重新建立目标扩展，形成截断边界。

标量与向量 load、较宽声明寄存器的读入均使用类型化写回。signed16 输入使用符号扩展；unsigned/raw16 输入使用零扩展。覆盖目的寄存器会清除旧 backing，避免后续操作读到前一条指令遗留的高位。f16 的符号实数片段仍使用其原有表示。

输入/结果策略只作用于声明16位的算术部分。mad.wide.u16 的累加数与结果声明为32位，不能按16位截断；shift 的 count 声明为u32，也不使用16位输入掩码。move/select 按 narrow/promoted 路径进行复制，算术掩码字段不额外作用于传输；类型化 load 与显式 cvt 保持其独立规范化边界。

移位计数保留声明 16 位的上限；mul.hi.u16 保留从第 16 位截取的产品位置。二者没有直接替换为同名 u32 指令。完整的逐操作机器对应仍需核对，不能从这两个选择推导所有实现均如此。

## 已有独立回归

[Integer16](../Tests/Execution/Integer16.lean) 使用真实统一 run，量化任意几何、线程、内存与 Oracle，无假设读值：

| 同一运算链 | 寄存器 4 的结果 |
| --- | --- |
| 两次 mov.u16 65535；add.u16；shr.u16 1；cvt.u32.u16，窄计算 | 32767 |
| 同一程序，保留精度 | 65535 |
| 保留计算，但 add 后插入 cvt.u16.u16 | 32767 |
| 仅 shr 位置采用窄策略 | 32767 |
| add 后覆盖为 0，再继续 | 0 |

另有实际退出且查询数为 0、mul.hi 声明位置、signed16 扩展检查。这是已表示精度策略下的统一执行回归；没有把它写成新的论文应用 Kernel 或完整 Consistent/Complete 候选证书。

[Integer16Masking](../Tests/Execution/Integer16Masking.lean)补充同一真实 run 的独立边界检查。程序先得到物理131070，并观察到其高半字为1，再使用该值计算第二次加法并右移两位：

| 第二次加法策略 | 高半字观察 | 最终消费者结果 |
| --- | --- | --- |
| 输入和结果均保留 | 1 | 65535 |
| 两个输入规范化、结果保留 | 1 | 32767 |
| 仅第0个输入规范化、结果保留 | 1 | 49151 |
| 输入保留、结果规范化 | 1 | 16383 |
| 输入规范化后再显式 cvt.u16.u16 | — | 16383 |

另检查 signed16 输入规范化时符号扩展、任意 Oracle 下无查询且退出、mad.wide 的32位累加数/结果保持，以及u32移位计数不被低16位截断。这些是共享解释器的局部执行回归，没有另建 Kernel 模型。

[Integer16MaskingRules](../Common/PTX/Integer16MaskingRules.lean)证明输入掩码使用名义16位值、未掩码时沿用物理读取，以及任意输出规范化都保留逻辑结果的低16位。它们是模型本身的性质，不是完整硬件对应证明。

[Integer16FrameRules](../Common/PTX/Integer16FrameRules.lean) 证明写回的控制/事件/寄存器不变性，并给出非 16 位类型的类型化写回与原普通写回的恒等式。现有 Kernel 用该恒等式适配证明，原 PTX、Pre/Post 和异步协议不因此改变。已有 TMA 轮询证明还需要保持新增的 backing 字段；[TmaRegisterBackingRules](../Common/PTX/TmaRegisterBackingRules.lean) 从真实 issue 语义证明该字段不变，供现有测试复用，没有新增异步测试或改变协议。当前应用重验结果由 [validation.json](../validation.json) 给出。

## 证据边界

[独立辅助参考](../References/Integer16/README.md)保存实际探针、工具/源码哈希和两种优化配置的 SASS，使用现有 CUDA 13.2.78 的 ptxas/cuobjdump，针对 sm80 编译四个小程序，检查默认优化和 -O0 的 SASS。它们均编译成功；观察到编译器插入掩码或作其他优化，没有在这些样本中获得未掩码额外精度的硬件反例。未执行 GPU 程序。工具版本与规范基准 CUDA 13.4.2 不同，不能据此认证规范覆盖或固定 profile 与实际编译器的等价。

当前实现给出了可检查的静态精度策略及其传播路径，算术输入掩码/符号扩展和结果规范化已按操作数独立接入；不把这些预设视为穷尽所有机器选择。mul.hi 的高位位置、移位宽度、比较及其他逐指令机器行为仍需规范核对。所有逐指令机器选择、加载高位、编译器掩码边界及其行为包含关系尚未证明；完整 16 位 ISA 对应和完整论文模型仍为未完成。Kernel 证书通过也只证明其原规约在当前模型下成立。
