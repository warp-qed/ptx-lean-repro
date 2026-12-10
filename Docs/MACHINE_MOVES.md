# 位宽匹配的符号字值复制

本页说明公共 mov 语义中的数据复制规则。规范基准为 [PTX ISA 9.4 的 mov 与操作数类型规则](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-mov)。浮点值仍采用论文的实数抽象。

## 文件与规则

| 文件 | 作用 |
| --- | --- |
| [Machine](../Common/PTX/Execution/Machine.lean) | moveTypeAccepts 检查复制兼容性；requireMoveType 保留原值；evalScalar 执行实际寄存器写入。 |
| [Codec](../Common/PTX/Base/Codec.lean) | 普通类型与内存编码检查；本规则不改变其数值解释或内存视图。 |
| [ShuffleTypes](../Common/PTX/Syntax/ShuffleTypes.lean) | 现有32位 shuffle 字值规则；与32位 mov 兼容性谓词双向对应。 |
| [OpaqueWordMove](../Tests/Execution/OpaqueWordMove/README.md) | 实际 PTX、固定 parser 导出的 AST，以及任意字宽/格式和源码执行证明。 |

对 bit-sized mov，若源值是符号浮点值 real(f,x)，复制要求：

```text
moveTypeAccepts(raw(w), real(f,x)) ↔ w.bytes = f.bytes
```

成功时仍得到同一个 real(f,x)，不把 x 编成某个整数，也不更改格式。其他值继续使用既有类型检查，包括整数位向量和已支持的 packed half 字值。错误宽度明确失败；有符号、无符号及显式浮点指令类型保留各自检查。

通用实际执行定理量化任意状态、几何、线程、机器策略、Oracle、格式和值：若源寄存器确实保存该值且字宽匹配，evalScalar 将相同值写入目标寄存器。它没有预设正确 Oracle、Kernel 输出或内存连线。普通寄存器之间的复制不消费 Oracle，不产生访存事件；正常推进 PC 和指令序号。warpId/nwarpId 等硬件位置寄存器保留既有外部采样规则，不属于这里的普通寄存器前提。

## 源码检查与边界

测试源码用精确二进制 f64 常量，经 b64 寄存器复制，再作为 f64 使用。证明从完整源码准入和公共 run 出发，检查退出、目标值等于源码中的原始常量，以及零 Oracle 查询。对应 AST 由固定工具生成并由源码审计核对。

这是保留符号值的复制规则，不是任意浮点/整数位重解释、IEEE 编码、数值转换或舍入认证。普通 raw 内存视图、混合位解释及其他尚未表示形式仍须单独接入。全部22项候选约束、原 Kernel PTX/Pre/Post、固定参数直接读取及异步协议保持。当前重验范围见 [validation.json](../validation.json)，完整模型与硬件包含关系尚未认证。

当前还存在已确认的零值表示缺口：源码准入接受 `mov.b32` 写入位零后再用 `mov.f32` 复制或 `st.global.f32` 保存，但运行时的类型检查会拒绝这些传递。浮点算术与 `realBytes` 已认识相同的规范零值，寄存器传值和保存边界尚未统一。该缺口属于公共语义的待修正项，不能用现有 Kernel 证书推断一般 PTX 传值已经完整。
