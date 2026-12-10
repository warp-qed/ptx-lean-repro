# 普通访存源码：限定符顺序与公共语义

规范固定为 [PTX ISA 9.4 的 ld](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-ld) 和 [st](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-st)。规范示例包含 `ld.global.relaxed.gpu.u32`、`ld.shared.acquire.gpu.u32`、`st.shared.release.cta.u32` 以及 `ld.local.volatile.u32`。这些状态空间在前的拼写与已有语义限定符在前的拼写，进入同一个解码器。

## 文件与数据流

| 文件 | 作用 |
| --- | --- |
| [Frontend/Memory](../Frontend/Memory.lean) | 从完整 opcode 分别检查 type、semantics、scope、space；两种顺序保留相同属性。 |
| [Frontend/ModuleFeatures](../Frontend/ModuleFeatures.lean) | 检查原始 opcode 的版本及目标条件，包括不可达指令。 |
| [Frontend/Module](../Frontend/Module.lean) | 将完整模块、声明、body 和统一指令准入连接起来。 |
| [MemoryQualifierOrder](../Tests/Frontend/MemoryQualifierOrder.lean) | 对任意操作数环境和操作数证明解码结果相同，并检查完整模块与非法形式。 |

例如，`ld.global.relaxed.gpu.u32` 与 `ld.relaxed.gpu.global.u32` 都得到原有 ScalarLoad：32 位无符号分量、global 空间、relaxed 语义、gpu scope 和 generic proxy。目的寄存器及地址使用同一解码结果。向量形式也先保留其分量数，再复用同一限定符检查。

解码结果相同意味着后续统一准入、step、事件生成及候选约束使用同一指令；没有增加第二套执行器或一致性标准。对应定理量化任意环境与操作数，也包括两种拼写都被拒绝的情形。

## 拒绝与证据边界

load 的 release、store 的 acquire、param 空间的 acquire、未知 scope 和未知限定符继续拒绝。完整模块仍检查声明与能力门限；`ld.local.volatile` 的 PTX9.0/9.1 边界在正常和不可达位置均检查。原完整源码接口的 PTX6.0/sm70 下限保持。

这些是源码解码及完整模块准入的证明，不是新的完整执行候选或硬件包含关系。现有访存语义、全部22项约束、Kernel PTX/Pre/Post 和异步协议保持；sink、b128、其他 packed 形式及未表示的缓存限定符仍是独立缺口。当前检查状态以 [validation.json](../validation.json) 为准。
