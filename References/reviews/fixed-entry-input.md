# 固定入口输入与描述符的统一读取

本文记录本轮方法和实际边界。验证记录必须绑定最终通过的源码，不能沿用修改前证书的哈希。

## 读取方法

`MemoryEnvironment.entryParameters` 是实际启动镜像。`ld.param` 直接读取这个镜像；缺失、类型不匹配或不完整字节使实际指令失败，不咨询 Oracle。该路径保留真实读取事件、地址和字节 payload，改变寄存器、PC 与指令时钟，但不消费 Oracle 查询。

`ParameterAddress.entryParameterAddress` 还识别启动元数据真实声明的 generic/global 参数别名。参数窗口在 global 窗口内，不把事件强行改成 `.param` 空间。`cvta.param` 根据同一元数据计算地址，并检查该地址能反向解析到原参数；不是将某个 kernel 常数当作通用地址。

scalar load、cp.async、线性 bulk copy 和 2D TMA 的源读取使用同一来源判定。普通 global/shared 数据保持 Oracle 候选值和原一致性检查；host 传入的指针值固定，不等于指针所指的所有内存都能直接读取。

`ParameterTensorMapInput` 检查完整128字节的符号 tensor-map 镜像。它没有实现 CUDA 不透明描述符的真实二进制编码，也不从首字节或期望输出猜测其余字段。实际 TMA 描述符读取和128字节事件仍保留；固定描述符不消费 Oracle 查询。

## 整段访问与源码准入

`makeMemoryAccess` 除原地址、对齐、不回绕、逐字节翻译和分配检查外，还检查整个字节跨度的来源连续性。普通/固定混合跨度、窗口冲突和不连续参数映射明确失败。该分支当前不实现跨来源的拼接访问，不能据此宣称完整 ISA 支持。对没有参数别名窗口的已有 kernel，该检查由实际空窗口元数据证明通过。

写入入口参数及其 advertised global 别名会失败，包括从普通存储开始、后来进入参数窗口的写入。只读约束同时用于 scalar、atomic 和 bulk 路径。

源级 `cvta.param` 仅接受地址寄存器或符号语法。完整模块准入还检查符号确为本入口声明的参数；extern shared 的数值 relocation 即使等于参数偏移，也不能冒充参数符号。手写公共 opcode 的准入另外拒绝非地址值和错误宽度的立即数。

## 复用及证明边界

已有 kernel 复用同一个公共执行器，没有按 kernel 名字选择读取模式。本轮不增强数值 Pre、不改 Post、不增加正确 Oracle/noMixed 假设，也不改变原 Consistent/ComponentConsistent 的约束、内存公理启用条件或因果边。

九个已有 kernel 与实际 MoE 三阶段组合在加入整段检查之前已重新验证。整段检查及源码准入修改后必须再次验证其最终依赖闭包，之后才能更新可携带记录与发布状态。

`HopperMatmulParam` 是128字节 MapA/MapB 按值传参的独立源码重建，拥有自己的 PTX、Lean 模型、Pre 和证明。已验证的输入选择与 Pre 可满足性不等于矩阵 Post 或同候选 ConsistentComplete 非空洞性。旧 global 描述符版本保留为诊断回归；改变 ABI 不证明旧 PTX 正确，也没有认证原作者98条指令源码。

完整论文模型、最终 Hopper 证明及 ISA/hardware fidelity 状态仍为未完成。

## 规范定位

[NVIDIA PTX ISA 9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html) §5.1.6/§5.1.6.1给出kernel参数的只读、host输入与global窗口包含关系；§6.4.1.1给出generic地址窗口规则；§9.7.10.23给出cvta.param的真实地址转换及版本/目标要求；§5.5.8说明tensor-map对象。这里的完整符号片段检查和跨来源拒绝是本实现明确记录的抽象与支持边界，不是CUDA二进制描述符编码认证。

## 本轮检查的缓存更正

开发检查发现历史基线的缓存复用只核对直接源码，随后插入已重编译依赖时，可能遗漏旧消费者的传递依赖变化。本轮相关记录已经隔离，不作为最终发布依据。重新验证从空项目缓存开始，并从Lean搜索路径移除旧项目编译产物；只保留固定外部依赖。开发时恢复已经成功的前缀也必须核对其全部传递依赖源码，且只能来自这次干净验证链。正式check_proofs.py同样从空缓存编译完整项目依赖闭包。
