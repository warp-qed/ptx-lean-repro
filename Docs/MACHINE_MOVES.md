# 符号字值复制与原始位传值

本页说明公共 mov 和 store 中的数据传递规则。规范基准为 [PTX ISA 9.4 的 mov 与操作数类型规则](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-mov)。浮点值仍采用论文的实数抽象。

## 文件与规则

| 文件 | 作用 |
| --- | --- |
| [Machine](../Common/PTX/Execution/Machine.lean) | moveTypeAccepts / requireMoveType 检查复制兼容性并保留原值；requireTransferType 检查寄存器传值；evalScalar 执行实际写回。 |
| [Codec](../Common/PTX/Base/Codec.lean) | acceptsRegister 检查传值位宽；encodeMemoryValue 将原始位模式按小端字节保存。严格的 accepts 仍用于数值及原子类型检查；raw 普通读取使用独立的 acceptsMemoryRead 复制谓词。 |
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

这三步适用于任意匹配位宽的 v，包含零字和非零字。零字的字节与已有 realBytes(f,0) 相同。原始寄存器值在传递中保持；内存事件使用实际编码的字节。普通数值读取和原子读取仍经过严格 requireType；raw 普通读取使用 requireLoadType 的复制分支，固定入口参数仍直接读取 host 字节。

通用实际执行定理量化任意状态、几何、线程、机器策略、Oracle、格式和值：若源寄存器确实保存该值且字宽匹配，evalScalar 将相同值写入目标寄存器。它没有预设正确 Oracle、Kernel 输出或内存连线。普通寄存器之间的复制不消费 Oracle，不产生访存事件；正常推进 PC 和指令序号。warpId/nwarpId 等硬件位置寄存器保留既有外部采样规则，不属于这里的普通寄存器前提。

## 源码检查与边界

测试源码用精确二进制 f64 常量，经 b64 寄存器复制，再作为 f64 使用。证明从完整源码准入和公共 run 出发，检查退出、目标值等于源码中的原始常量，以及零 Oracle 查询。对应 AST 由固定工具生成并由源码审计核对。

TypedBitTransfer 的源码同时经过完整模块检查和公共 run。其有限程序的证明复用共同 run_step_of_eval、实际 store 和分配检查，保留 threadStart/threadExit。标量复制与 store 不消耗 Oracle；向量操作保留原有的分量顺序查询。原有整向量对齐检查独立于分量传值兼容性。

同宽 raw 访存保留 `real(f,x)` 的格式和完整 `realBytes(f,x)`：`acceptsRegister(raw(w),real(f,x)) ↔ w.bytes=f.bytes`。`encodeRawScalar` 编码这些原字节；普通 raw 读取通过 `requireLoadType` 的复制分支接收同宽符号值，数值及原子类型规则不变。`evalLoad`/`evalStore` 和向量分量仍共用原来的地址、分解、查询、事件及一致性约束。声明宽度适配在等宽处沿用复制规则；更宽符号值不伪造整数截断。

固定入口的 raw 解码先保留整数原字节；非整数载荷只在格式、宽度、每一个符号片段及完整重编码都匹配时重建符号实数，既有 packed half 路径保留。它不查询 Oracle，也不猜测缺失数据。全零 raw 字节继续解码为原始整数零。

[RawFloatMemory](../Tests/Execution/RawFloatMemory/README.md) 的完整源码检查 `f32 → b32 → f32` 和 `f64 → b64 → f64`，证明退出、两个数学值 `1` 和恰好两次 Oracle 查询；另有任意非零 f32/f64 固定载荷解码及通用实际加载/存储定理。该显式 Oracle 是局部执行用例的输入，不构成 Kernel 的新 Pre，也不自动证明全局 Consistent。

复制/保存位模式与按数值解释位模式是不同义务。MachineState.real 已识别匹配宽度的零字；非零原始字的浮点数值解释、一般 raw/float 内存视图及 IEEE 舍入仍未完整接入。泛型函数定理量化格式和值，具体源码准入仍受支持表限制，本源码用例为 f32/f64。全部22项候选约束、原 Kernel PTX/Pre/Post、固定参数直接读取及异步协议保持。当前重验范围及 pending 状态见 [validation.json](../validation.json)，完整模型与硬件包含关系尚未认证。

## 准入与辅助实现

当前实际源码中的等宽浮点 store 进入普通 scalar/vector Opcode。`foundationRegisterMemoryWidth` 仍只开放已表示的整数/raw 声明宽度适配；`storeMemoryValue` 的等宽浮点分支属于公共辅助函数，不能因为该分支存在就声称浮点 RegisterMemory wrapper 已经准入。该分支的传值检查已随公共实现保持一致，不增加较宽浮点寄存器截断、转换或新的源码形式。

条件复制 selp 与 mov 共用 requireMoveType：两个源值分别通过同一复制兼容性检查，谓词决定选中字，writeInputValue 继续按原机器策略写回。数值/原子读取的 requireType、固定参数输入和22项约束保持。对应固定 [ISA §9.7.7.3 selp](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#comparison-and-selection-instructions-selp)。

[TypedSelection](../Tests/Execution/TypedSelection/README.md) 的真实源码计算一个有效谓词，再对该谓词及其否定分别选择原始字；通用执行定理另覆盖任意匹配字和符号 f32 的 b32 条件复制。此项不增加格式准入，也不把位复制当作数值解释。当前源码的 Kernel 整合和公理检查范围见 validation.json。

## 与论文范围的关系

[论文 §5.1](https://arxiv.org/html/2611.04447v1#S5.SS1) 明确排除浮点位重解释，并将 ld.f32 后接 st.b32 列为限制。同宽 raw 符号传输是本项目的额外扩展，保留实数片段而不解释 IEEE 位。进一步的非零位数值解释、符号截断和 IEEE 语义不作为论文复现的前置任务；论文必要机制及 REQUIREMENTS 的剩余验收仍须独立完成。
