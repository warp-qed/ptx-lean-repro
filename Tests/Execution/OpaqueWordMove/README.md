# 位宽匹配的浮点字值复制

本测试检查 mov.b64 复制已有 f64 符号值，再作为 f64 使用的实际源码执行；同时量化所有已建模格式和匹配字宽。它使用公共解释器，不建立 Kernel 专用语义，也不计入正式 Kernel 数量。

| 文件 | 内容 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 四条指令：载入精确 f64 常量，经 b64 寄存器复制，再回到 f64，最后退出。 |
| [Source.lean](Source.lean) | 固定 parser/serializer 从同目录 PTX 生成的语法树；源码审计检查二者一致。 |
| [Proof.lean](Proof.lean) | 字宽匹配、实际寄存器复制、32位规则与 shuffle 字值规则对应、宽度不符拒绝，以及完整源码的退出、数值保留和零 Oracle 查询。 |

建议按 PTX → Source → Proof 阅读。公共规则及边界见 [MACHINE_MOVES](../../../Docs/MACHINE_MOVES.md)。这里证明实际 step/run 与源码准入；没有构造完整 Consistent 候选，也没有认证 IEEE 数值、任意浮点/整数位重解释或其他传输指令。
