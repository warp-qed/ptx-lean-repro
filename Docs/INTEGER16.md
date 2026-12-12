# 16 位整数：声明值与物理计算精度

依据固定 [PTX ISA 9.4 §9.6.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#machine-specific-semantics-of-16-bit-code)，16 位声明不能自动等同于每一步都截断到 16 位。当前公共解释器表示窄计算、保留32位中间精度，以及32位算术中各16位输入和16位结果的独立规范化选择；它们是同一实现的静态执行参数。

## 表示和实际连接

[Arithmetic](../Common/PTX/Semantics/Arithmetic.lean) 的 MachineProfile.integer16Execution 按静态 PC 给出 Integer16Execution 记录：是否采用32位 promoted 算术、三个16位数据操作数各自是否规范化、16位算术结果是否规范化，以及提升后移位采用16位还是32位计数边界。同一次启动所有线程、同一位置的所有循环迭代使用同一策略；该参数不接收数据、Oracle 或预期结果。

narrow 与 retain32 是当前两种基本预设；canonicalInputs32 将算术输入规范化到声明16位后，再保留32位结果；canonicalResult32 保留输入精度，但在算术结果处建立16位边界。记录也可只规范化第0、1或2个输入。输入和结果不再被迫同时截断。

[Machine](../Common/PTX/Execution/Machine.lean) 的 integer16ArithmeticWord 先按声明类型检查输入；启用输入规范化时，从实际逻辑16位值作符号/零扩展，忽略生产者额外高位。关闭时保留原 integer16Word 的物理字。integer16Result 独立控制算术写回：保留完整物理结果，或将低16位按指令 signed 标志重新扩展。逻辑寄存器仍是 bits16，物理 backing 仍是32位。

[Machine](../Common/PTX/Execution/Machine.lean) 保留声明的 Scalar.bits 16，同时以 integer16Backing 保存额外物理位。令逻辑值为 l、物理字为 w，则写入保留结果时：

```text
registers[dst]       = bits16(low16(w))
integer16Backing[dst] = some(w)
```

16 位操作先完成原有逻辑类型检查，再按指令策略读取物理字或逻辑值。move/select、整数一元/二元、比较、移位及乘加已连接；wide 结果仍按声明写入 32 位。显式整数 cvt 从声明位宽的值计算并重新建立目标扩展，形成截断边界。

标量与向量 load、较宽声明寄存器的读入均使用类型化写回。signed16 输入使用符号扩展；unsigned/raw16 输入使用零扩展。覆盖目的寄存器会清除旧 backing，避免后续操作读到前一条指令遗留的高位。f16 的符号实数片段仍使用其原有表示。

输入/结果策略只作用于声明16位的算术部分。mad.wide.u16 的累加数与结果声明为32位，不能按16位截断；shift 的 count 声明为u32，也不使用16位输入掩码。move/select 按 narrow/promoted 路径进行复制，算术掩码字段不额外作用于传输；类型化 load 与显式 cvt 保持其独立规范化边界。

移位的静态 physicalShiftCount 选择名义16位或完整32位计数上限；仅在 promoted 分支生效。两种选择都先按原规则取得实际32位物理输入，保留完整u32计数、原输入/结果规范化和名义16位目的寄存器。mul.hi.u16 仍保留从第16位截取的产品位置，没有据此将所有操作统一替换为同名u32指令。完整的逐操作机器对应仍需核对。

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

[Integer16MaskingRules](../Common/Proof/Values/Integer16MaskingRules.lean)证明输入掩码使用名义16位值、未掩码时沿用物理读取，以及任意输出规范化都保留逻辑结果的低16位。它们是模型本身的性质，不是完整硬件对应证明。

[Integer16FrameRules](../Common/Proof/Values/Integer16FrameRules.lean) 证明写回的控制/事件/寄存器不变性，并给出非 16 位类型的类型化写回与原普通写回的恒等式。现有 Kernel 用该恒等式适配证明，原 PTX、Pre/Post 和异步协议不因此改变。已有 TMA 轮询证明还需要保持新增的 backing 字段；[TmaRegisterBackingRules](../Common/Proof/Execution/Collectives/TmaRegisterBackingRules.lean) 从真实 issue 语义证明该字段不变，供现有测试复用，没有新增异步测试或改变协议。当前应用重验结果由 [validation.json](../validation.json) 给出。

## 已证明的逐指令对应与实际解释器连接

[Integer16OperationCorrespondence](../Common/Proof/Correspondence/Integer16OperationCorrespondence.lean) 采用独立的符号输入 a、b 和 signed/unsigned 扩展 E，证明以下三类关系。a、b 是任意16位值，count 是任意32位值。

```text
low_destination_width(productRetained(E(a), E(b))) = product16(a, b)
low16(shiftRetained(E(a), count))                   = shift16(a, count)
compare32(E(a), E(b))                              = compare16(a, b)
```

| 运算 | 本项对应范围 | 保留的区别 |
| --- | --- | --- |
| mul.lo / mul.hi / mul.wide | signed、unsigned；任意两个16位输入 | lo/hi 的名义目的宽度16，wide 的目的宽度32；hi 从第16位截取 |
| shl / shr | signed、unsigned；任意u32计数 | 当前 promoted 语义表示16/32两种静态计数上限；count 仍完整读u32 |
| setp 的整数比较 | eq、ne、lt、le、gt、ge | signed 使用符号扩展和有符号次序，unsigned 使用零扩展和无符号次序 |

乘法对应保留结果宽度，不能通过统一截断16位来证明 wide。右移的证明还检查符号扩展后的高位填充；比较的证明检查扩展的单射性及 signed/unsigned 次序，而不是仅验证几个常数输入。

[Integer16ExecutionCorrespondence](../Common/Proof/Correspondence/Integer16ExecutionCorrespondence.lean) 将这些等式连接到实际 evalScalar 的成功结果。profile 在当前静态PC选择 promoted，并规范化所需16位输入时，任意原物理 backing、任意输出规范化和移位计数上限选择、任意 Oracle 下，目的寄存器的名义结果均满足上述关系。product 与 shift 覆盖其表示参数；setp 执行连接覆盖无额外 Boolean combine、无第二目的寄存器的六种比较形式。

这里的输入规范化条件是被量化的 profile 选择及类型化源值条件，未加入任何 Kernel Pre。它们不是宣称每台GPU或每个编译器都采用这些选择；额外精度 profile 的完整机器包含关系仍待证明。

[Integer16Operations](../Tests/Execution/Integer16Operations.lean) 用两段实际统一 run 检查上述条件为何必要：

| 同一消费位置的策略 | 生产者物理值 / 名义值 | 消费结果 |
| --- | --- | --- |
| mul.hi 输入保留 | 131070 / 65534 | 名义高半字65528 |
| 仅 mul.hi 输入规范化 | 同一生产者 | 名义高半字65532 |
| 相等比较输入保留 | 65536 / 0，与0比较 | false |
| 仅比较输入规范化 | 同一生产者 | true |

所有运行结果均量化任意几何、线程、内存和 Oracle。它们说明当前静态 profile 模型中的精度边界，不是硬件测量、编译器等价证明或新的完整候选证书。新证明没有更改 profile、运行语义、指令准入、公共约束或原应用规约。




## 普通二元、一元运算与除零的对应

| 文件 | 内容与依赖作用 |
| --- | --- |
| [Integer16BinaryCorrespondence](../Common/Proof/Correspondence/Integer16BinaryCorrespondence.lean) | 任意16位输入下的全部10种二元运算及 neg/abs/not 的提升计算与低16位关系；含 signed 两种既有舍入、除零 unspecified 和 signed 溢出回绕。 |
| [Integer16BinaryExecutionRules](../Common/Proof/Correspondence/Integer16BinaryExecutionRules.lean) | 把上述关系连接到实际 evalScalar 和目的寄存器；另从真实 chooseInteger 成功结果推出允许值集合及实际 Oracle 查询次数。 |
| [integer16-arithmetic-check.json](../References/integer16-arithmetic-check.json) | 这两个模块的完整传递源码绑定和检查范围。 |

令 E 为 signed 符号扩展或 unsigned/raw 零扩展。`canonical_binary_outcome` 对 add/sub/mulLow、and/or/xor、min/max、div/rem 证明：

```text
lowOutcome(integerBinary(profile, op, signed, E(a), E(b)))
  = integerBinary(profile, op, signed, a, b)
```

这里 lowOutcome 将指定的32位结果投影为低16位，将 unspecified 保持为 unspecified。因此除零没有非零前提或指定答案：`canonical_binary_allows` 对任意允许的32位答案，推出其低16位仍属于名义运算的允许结果集合。signed quotient/remainder 同时保留 profile 的 towardZero 与 towardNegativeInfinity；证明以整数 tdiv/tmod 或 fdiv/fmod 及位宽模约束核对，没有排除最小负数除以负一的回绕情况。

`canonical_unary` 对 neg/abs 采用 signed 扩展，对 not 采用 unsigned 扩展，证明实际低字与名义运算相同；abs 明确保留符号位并处理取负后的低位，而不是假定结果能在有符号16位正数范围内表示。

`evalScalar_canonical16_binary` 从真实成功的 promoted 分支提取实际 chooseInteger 答案，继而推出目的寄存器属于名义允许结果；`evalScalar_canonical16_unary` 连接真实一元分支。所需输入掩码仍是明确的静态 profile 比较范围，输出规范化选择、生产者物理 backing、线程、几何和 Oracle 保持任意。没有修改 Kernel Pre、解释器、准入、22项约束或异步语义。

固定 [PTX9.4 div/rem 条款](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#integer-arithmetic-instructions-div)规定除零为未指定的机器结果。真实 `chooseInteger_allows_and_query` 证明：指定结果不消费 Oracle，未指定结果成功时恰消费一个实际同宽查询；错误类型不会被该成功定理当作合法数值。此处允许任意结果是保守模型的范围，不要求不同动态除零操作选择同一个答案。

这些结果补齐当前规范化输入范围的普通二元/一元算术对应，不认证所有未掩码的额外精度策略、实际编译器选择或完整16位机器行为包含关系。原独立 run 回归继续保留，本项没有新增测试程序或构造新的应用候选。

## 证据边界

[独立辅助参考](../References/Integer16/README.md)保存实际探针、工具/源码哈希和两种优化配置的 SASS，使用现有 CUDA 13.2.78 的 ptxas/cuobjdump，针对 sm80 编译四个小程序，检查默认优化和 -O0 的 SASS。它们均编译成功；观察到编译器插入掩码或作其他优化，没有在这些样本中获得未掩码额外精度的硬件反例。未执行 GPU 程序。工具版本与规范基准 CUDA 13.4.2 不同，不能据此认证规范覆盖或固定 profile 与实际编译器的等价。

当前实现给出了可检查的静态精度策略及其传播路径，算术输入掩码/符号扩展和结果规范化已按操作数独立接入；不把这些预设视为穷尽所有机器选择。规范化输入下的普通二元/一元、乘法模式、声明宽度移位和六种比较已逐项证明名义结果对应，并接入实际解释器；未规范化输入及其他机器相关选择仍需独立核对。所有逐指令机器选择、加载高位、编译器掩码边界及其行为包含关系尚未证明；完整 16 位 ISA 对应和完整论文模型仍为未完成。Kernel 证书通过也只证明其原规约在当前模型下成立。

## 提升后移位的两种计数边界

| 文件 | 作用 |
| --- | --- |
| [Arithmetic](../Common/PTX/Semantics/Arithmetic.lean) | Integer16Execution.physicalShiftCount 是每静态PC固定的布尔选择；physical32 预设开启完整32位提升移位。 |
| [Machine](../Common/PTX/Execution/Machine.lean) | integerShift16Promoted 接入原evalScalar；false使用min(count,16)，true使用min(count,32)。没有新解释器或Oracle。 |
| [Integer16ShiftSpecification](../Common/Proof/Correspondence/Integer16ShiftSpecification.lean) | 按每一位独立表示左移、无符号右移及有符号填充，再比较实际移位；证明任意两种计数策略下规范化输入的名义低16位结果相同。 |
| [Integer16ExecutionCorrespondence](../Common/Proof/Correspondence/Integer16ExecutionCorrespondence.lean) | 原实际成功执行定理保留原签名，量化新计数选择，不添加Kernel Pre。 |
| [Integer16Operations](../Tests/Execution/Integer16Operations.lean) | 同一统一run对大于16的真实u32计数检查两种边界、输入规范化和退出/零查询。 |
| [integer16-shift-check.json](../References/integer16-shift-check.json) | 当前检查范围及完整传递源码绑定。 |

§9.6.1明确保留16位程序在32位数据通路上的机器相关精度。只实现一个固定16位计数边界，不能据此认证所有提升行为。这里扩充保守的静态选择集合；不声称每种选择都由某个具体GPU或编译器产生，也不声称这两种选择穷尽所有机器相关语义。

以未规范化物理输入w、完整u32计数c、输出位i为例，独立位规范先取q=min(c,16或32)：左移选择w[i−q]（i<q时为0）；无符号右移选择w[q+i]；有符号右移在q+i≥32时填充w的符号位。promoted_shift_bit 对任意输入字、计数、方向、signed标志和每一输出位证明实际解释器辅助函数满足此规范。

canonical_promoted_shift 进一步证明，对正确符号/零扩展的任意16位输入a：

```text
low16(promotedShift(choice, extend(a), count)) = nominalShift16(a, count)
```

该等式只比较本次写回的名义低16位，不表示两种策略的完整物理 backing 相同，也不推出后续继续保留高位的整个程序等价；显式cvt或类型化传输的规范化边界仍须单独使用。

输入规范化是该对应定理的比较范围，不是所有执行的假设。实际执行仍允许保留高半字：同一程序先计算65535×65535，物理结果0xfffe0001、名义结果1，再右移17位并显式cvt.u32.u16。名义计数上限得到65534，完整32位计数得到32767；只规范化消费者输入得到0。三个结果均由原公共run推出，几何、线程、内存及Oracle任意。没有假设读值或GPU测量；不能把这三个模型结果称作硬件观测。

现有预设narrow、retain32、canonicalInputs32及canonicalResult32保持名义计数行为；physical32增加完整提升选择。所有异步协议、22项一致性条件、原Kernel PTX/Pre/Post保持。由于本项修改了公共执行语义，现有应用及共享证明必须按当前源码重验；通过范围以validation.json为准，不能移用修改前的产物。
