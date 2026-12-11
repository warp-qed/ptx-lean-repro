# 条件选择的位传值回归

本用例检查 `selp` 作为条件复制保留源字，不要求先把位模式解释成数学浮点数。普通数据读取的 Oracle 类型检查继续独立生效。

| 文件 | 作用 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 先向两个 f32 寄存器写入原始字1/0，计算一个有效谓词，再分别以该谓词及其否定选择两个结果。 |
| [Source.lean](Source.lean) | 固定 parser 导出的真实源 AST，包含 PTX 源哈希。 |
| [Proof.lean](Proof.lean) | 量化任意源字和布尔选择的公共执行证明，以及完整模块检查、源码运行和最终寄存器/退出/查询检查。 |

建议按 PTX、Source、Proof 阅读。`actual_selection_preserves_words` 覆盖公共辅助语义中的任意格式及匹配位宽，保留任意几何、线程、机器策略和 Oracle；源寄存器和谓词的前提只描述局部操作数。它不是对所有格式的源码准入声明，实际源码用例为 f32。

`actual_word_selection_keeps_symbolic_real` 检查 b32 条件复制保留符号 f32 值。它没有把实数转换为整数位，也没有引入 IEEE 舍入。

`source_reaches_exit`、`source_keeps_both_selected_words` 和 `source_uses_no_oracle` 从同一真实 PTX 的完整模块解码和公共 run 出发，检查两条选择分支输出原始字1/0、程序退出及零查询。原始字1不表示数学浮点数1.0。此用例是局部解释器回归，未构造完整 Consistent/Complete 候选，也不认证驱动 ABI 或硬件。
