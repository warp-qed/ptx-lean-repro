# 同宽符号浮点原始字访存

本目录用完整 PTX 模块检查 `f32 → b32 → f32` 和 `f64 → b64 → f64` 的普通访存传输。源常量分别为 `0f3f800000` 和 `0d3ff0000000000000`，均为数学上的 `1`，不是整数位模式 `1`。

| 文件 | 内容 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 两条非零浮点传输链；每条先按 bit-size 写入，再读取并按浮点类型写出。 |
| [Source.lean](Source.lean) | 固定解析器由该 PTX 生成的语法树；完整模块、目标和指令准入仍由公共 Frontend 检查。 |
| [Proof.lean](Proof.lean) | 类型/字节复制、固定参数解码、声明宽度适配、实际加载/存储与完整源码执行证明。 |

阅读顺序为 PTX、Source、Proof。`source_program_checked` 连接实际模块与指令表；`actual_checked_source_outputs` 从同一公共 `run` 推出退出、两次 Oracle 查询及两个数学值 `1`。查询答案是本地执行回归的显式输入，不是 Kernel 的 Pre 或正确 Oracle 假设；该回归本身不宣称全局 `Consistent` 或原 Kernel Post。通用 `actual_raw_load`/`actual_raw_store` 定理同时核对真实事件、地址分配检查和原始 `realBytes`，不替换解释器。

符号实数按完整格式与字节片段传输，不产生 IEEE 整数位模式。数值读取与原子操作仍使用严格类型规则；raw 普通读取允许同宽符号值，之后仍须满足原来的读源和逐字节一致性约束。固定入口从 host 字节完整解码并核对重编码，不使用 Oracle 或缺失数据回退。较宽符号值的截断、任意非零位模式的数值解释和 IEEE 舍入仍未完成。当前整合验证状态见仓库根 [validation.json](../../../validation.json)。

范围定位：[论文 §5.1](https://arxiv.org/html/2611.04447v1#S5.SS1) 将浮点/原始字位视图往返列为原模型限制。本目录是独立增加的同宽符号传输扩展，不计作论文已经实现的机制，也不提供 IEEE 位解释。
