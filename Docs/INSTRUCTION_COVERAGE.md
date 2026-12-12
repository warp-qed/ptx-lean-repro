# 指令支持范围

准入与实际执行采用同一个 [Admission](../Common/PTX/Syntax/Admission.lean) 和 [Unified](../Common/PTX/Execution/Unified.lean)。各形式、限定符、语义抽象和代表测试见 [ISA_MAPPING](ISA_MAPPING.md)；机器可读的模块依赖见 [模型清单](../References/model-inventory.json)。这里不使用构造器数量代表论文 81 个形式的覆盖率。

[实际指令使用索引](../References/instruction-uses.json) 由固定 parser 从已登记 Kernel 的真实 PTX 提取，核对 Ptx.lean 导出，记录 opcode 完整拼写、操作数语法形状及静态源码序号。它用于定位当前程序依赖，既不枚举解释器全部支持形式，也不判断独立语义对应。生成命令为 scripts/inventory_instruction_uses.py，--check 进入统一源码审计。

| 指令族 | 当前连接范围 | 明确未完成 |
| --- | --- | --- |
| 标量、分支、谓词、普通读写、整数原子 | 已表示的整型与精确实数形式、动态控制流、入口直接读取 | 剩余 packed/sink/b128、整数浮点互转和完整目标限制 |
| 向量/较宽声明寄存器 | 普通 v2/v4、受限 32 位 v8；整数/raw 扩展与截断；16 位静态精度策略及规范化输入的乘法/移位/比较写回对应（[详情](INTEGER16.md)） | 其余类型/宽度组合，以及完整16位机器行为包含关系 |
| barrier/shuffle/fence | 无计数及显式计数 CTA sync（[边界](CTA_BARRIERS.md)）、四种 shfl.sync、已表示 acq_rel/sc/alias/async/tensormap fence | arrive/reduction barrier、显式计数的完整 warp/退出/收敛对应、受限/fabric proxy |
| cp.async/bulk/mbarrier | 已表示普通复制、四条线性 bulk、分组与对象协议 | 完整异步访问粒度对应、其余 bulk/report/multicast 形式 |
| TMA | incoming 非交错 tiled 2D；固定入口与已表示普通来源；global-address 更新/发布/消费的原输入下全称功能正确性及同一 Consistent/Complete 联合见证 | 其余维度/方向/模式、其他更新字段、原生描述符位编码 |
| ldmatrix/MMA/WGMMA | 当前 dense half/BF16 的已表示形状及同步协议 | 其余 dtype/形状与完整 ISA 对应 |

不支持的指令或协议明确拒绝；拒绝只能说明支持边界清晰，不能自动证明完整覆盖。所有具体 Kernel 的支持范围由自己的源码、Pre/Post 和最终证书约束。

普通 ld/st 已表示形式接受状态空间在前的规范示例拼写，并与已有语义限定符在前的拼写使用相同指令；形式、属性保留及模块边界见 [MEMORY_SOURCE_FORMS](MEMORY_SOURCE_FORMS.md)。这不增加 sink/b128/packed 或未表示限定符的支持声明。

Bit-sized mov 的宽度匹配复制保留符号浮点值的格式与数值；浮点类型的 mov/store 另保留匹配宽度的原始位模式，标量与向量分量共用传值检查；RegisterMemory 的等宽浮点辅助分支也保持一致，但浮点 wrapper 仍未开放准入。实际源码与向量成功/对齐/查询边界见 [MACHINE_MOVES](MACHINE_MOVES.md)。传输位模式不提供任意非零位模式的浮点数值解释；一般 raw/float 内存视图仍未完整接入。

selp 复用 mov 的纯复制兼容性检查，保留原谓词和16位写回策略；实际源码的真假选择分支、字值、退出及零查询见 [TypedSelection](../Tests/Execution/TypedSelection/README.md)。这是条件复制接入，不提供任意非零位模式的数值解释或一般 raw/float 内存视图。

同宽符号浮点 raw 访存现接入公共编码、普通加载/存储、声明宽度适配及固定参数解码，见 [RawFloatMemory](../Tests/Execution/RawFloatMemory/README.md)。规范对应固定 ISA §9.4 表26的 bit-size 同宽类型规则；原始字保持符号格式及完整字节。仅 raw 普通读取扩展为复制兼容性；数值/原子读取、22项约束和异步协议不变。任意非零位模式的数值解释、较宽符号值截断及完整硬件对应仍未完成，当前 Kernel 整合状态见 validation.json。
