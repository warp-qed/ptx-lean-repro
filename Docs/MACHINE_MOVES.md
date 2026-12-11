# 符号字值复制与原始位传值

本页说明公共 mov 和 store 中的数据传递规则。规范基准为 [PTX ISA 9.4 的 mov 与操作数类型规则](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-mov)。浮点值仍采用论文的实数抽象。

## 文件与规则

| 文件 | 作用 |
| --- | --- |
| [Machine](../Common/PTX/Execution/Machine.lean) | moveTypeAccepts / requireMoveType 检查复制兼容性并保留原值；requireTransferType 检查寄存器传值；evalScalar 执行实际写回。 |
| [Codec](../Common/PTX/Base/Codec.lean) | acceptsRegister 检查传值位宽；encodeMemoryValue 将原始位模式按小端字节保存。严格的 accepts 仍用于类型化输入。 |
| [Memory](../Common/PTX/Semantics/Memory.lean)、[VectorMemory](../Common/PTX/Semantics/VectorMemory.lean)、[RegisterMemory](../Common/PTX/Execution/RegisterMemory.lean) | 标量 store 与向量分量预检查使用同一传值检查；RegisterMemory 的等宽浮点辅助分支复用它，但该浮点 wrapper 不属于当前统一准入形式。保留原地址、对齐、参数只读、分量排序和事件规则。 |
| [ShuffleTypes](../Common/PTX/Syntax/ShuffleTypes.lean) | 现有32位 shuffle 字值规则；与32位 mov 兼容性谓词双向对应。 |
| [OpaqueWordMove](../Tests/Execution/OpaqueWordMove/README.md) | 实际 PTX、固定 parser 导出的 AST，以及任意字宽/格式和源码执行证明。 |
| [TypedBitTransfer](../Tests/Execution/TypedBitTransfer/README.md) | 任意匹配位模式的复制/编码性质，以及真实 f32/f64 源码的寄存器、退出、写入地址、字节和查询检查。 |

对 bit-sized mov，若源值是符号浮点值 real(f,x)，复制要求：

```text
moveTypeAccepts(raw(w), real(f,x)) ↔ w.bytes = f.bytes
```

成功时仍得到同一个 real(f,x)，保留格式和符号值。整数位向量与已支持的 packed half 字值继续按各自兼容性检查；错误宽度明确失败。

对按浮点类型复制或保存的原始字，传递规则为：

```text
acceptsRegister(float(f), bits(n,v)) ↔ n = 8*f.bytes
requireMoveType / requireTransferType 成功结果 = 原始 bits(n,v)
encodeMemoryValue(float(f), bits(n,v)) = 大小 f.bytes 的小端整数原字节
```

这三步适用于任意匹配位宽的 v，包含零字和非零字。零字的字节与已有 realBytes(f,0) 相同。原始寄存器值在传递中保持；内存事件使用实际编码的字节。普通读取的 Oracle 仍经过严格 requireType，固定入口参数仍直接读取 host 字节。

通用实际执行定理量化任意状态、几何、线程、机器策略、Oracle、格式和值：若源寄存器确实保存该值且字宽匹配，evalScalar 将相同值写入目标寄存器。它没有预设正确 Oracle、Kernel 输出或内存连线。普通寄存器之间的复制不消费 Oracle，不产生访存事件；正常推进 PC 和指令序号。warpId/nwarpId 等硬件位置寄存器保留既有外部采样规则，不属于这里的普通寄存器前提。

## 源码检查与边界

测试源码用精确二进制 f64 常量，经 b64 寄存器复制，再作为 f64 使用。证明从完整源码准入和公共 run 出发，检查退出、目标值等于源码中的原始常量，以及零 Oracle 查询。对应 AST 由固定工具生成并由源码审计核对。

TypedBitTransfer 的源码同时经过完整模块检查和公共 run。其有限程序的证明复用共同 run_step_of_eval、实际 store 和分配检查，保留 threadStart/threadExit。标量复制与 store 不消耗 Oracle；向量操作保留原有的分量顺序查询。原有整向量对齐检查独立于分量传值兼容性。

当前 raw 格式访存只为既有 half/packed half 提供符号实数字节；f32/f64 符号实数通过 b32/b64 的等宽访存视图尚未接入。原始 bits 位向量仍按既有 raw 编码处理。该缺口需要按 bit-size 兼容性和原字节约束补齐。

复制/保存位模式与按数值解释位模式是不同义务。MachineState.real 已识别匹配宽度的零字；非零原始字的浮点数值解释、一般 raw/float 内存视图及 IEEE 舍入仍未完整接入。泛型函数定理量化格式和值，具体源码准入仍受支持表限制，本源码用例为 f32/f64。全部22项候选约束、原 Kernel PTX/Pre/Post、固定参数直接读取及异步协议保持。当前重验范围及 pending 状态见 [validation.json](../validation.json)，完整模型与硬件包含关系尚未认证。

## 准入与辅助实现

当前实际源码中的等宽浮点 store 进入普通 scalar/vector Opcode。`foundationRegisterMemoryWidth` 仍只开放已表示的整数/raw 声明宽度适配；`storeMemoryValue` 的等宽浮点分支属于公共辅助函数，不能因为该分支存在就声称浮点 RegisterMemory wrapper 已经准入。该分支的传值检查已随公共实现保持一致，不增加较宽浮点寄存器截断、转换或新的源码形式。

条件复制 selp 与 mov 共用 requireMoveType：两个源值分别通过同一复制兼容性检查，谓词决定选中字，writeInputValue 继续按原机器策略写回。普通数据读取的 requireType、固定参数输入和22项约束保持。对应固定 [ISA §9.7.7.3 selp](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#comparison-and-selection-instructions-selp)。

[TypedSelection](../Tests/Execution/TypedSelection/README.md) 的真实源码计算一个有效谓词，再对该谓词及其否定分别选择原始字；通用执行定理另覆盖任意匹配字和符号 f32 的 b32 条件复制。此项不增加格式准入，也不把位复制当作数值解释。当前源码的 Kernel 整合和公理检查范围见 validation.json。
