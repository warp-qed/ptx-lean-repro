# 信任边界

- Lean 4.35.0 内核与固定 Mathlib；允许的逻辑公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- PTX 数学语义、Kernel 的 Pre/Post、布局及数值抽象需要人工审核；无占位证明不等于模型可靠性已证明。
- 固定版本的外部 Python parser 和 serializer，以及本项目存储声明扩展仍属于翻译信任边界。源码哈希、AST 再生成与 Lean 解码核对提供证据，不能当作已验证 parser。
- 启动参数是不可变 host 字节，普通数据与集体结果仍由 Oracle/公共约束处理。原生 ABI、物理地址布局和符号 tensor-map 到 CUDA 位编码的对应尚未认证。
- 浮点使用精确实数和带格式符号字节；不声称 IEEE 舍入、NaN/Inf 或数值误差界。
- 按论文保留 ISA 未定义行为不发生、编译器及硬件正确实现 PTX 等外部假设；一般 UB-freedom 与硬件包含关系未证明。
- 机器相关 16 位运算使用静态 PC 精度策略和物理 backing；策略已接入解释器，但不构成所有 PTX 实现/编译器行为的包含证明，见 [INTEGER16](INTEGER16.md)。
- 作者 Lean/PTX 源码未获得，独立重建证明与作者源码身份分别记录。

固定版本与来源在 [toolchain.lock.json](../toolchain.lock.json)、[sources.lock.json](../References/sources.lock.json)。生成证明的模型或自动化输出不属于额外逻辑公理，必须经 Lean 检查。
