# 完全重叠、物理位置与虚拟别名的 moral-strength 条件

固定依据是 [PTX ISA9.4 / CUDA13.4.2 §8.2–8.2.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-operations)、[§8.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#proxies)与[§8.7](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#morally-strong-operations)。

规范区分虚拟地址与物理位置：操作 overlap 按虚拟地址范围交集判断；完全重叠涉及相同物理位置。同时，不同虚拟别名即使用同种 generic 访问方法，也按不同 proxy 处理，需要 alias proxy fence 建立顺序。因此，只检查物理字节相同不足以推出 moral strength。

## 公共对应

[AliasMemoryStrengthSpecification](../Common/Proof/Correspondence/AliasMemoryStrengthSpecification.lean)将三个条件分别表示：

| 条件 | 定义 |
| --- | --- |
| 物理位置身份 | 起始虚拟地址经原 layout 翻译为同一 PhysicalByte，且声明访问宽度相同 |
| 地址 proxy 兼容 | 同一状态空间、同一起始虚拟地址 |
| 访问方法 proxy | 原 generic/async/tensormap 标签相同 |

物理位置定义只使用翻译后的起始位置与声明宽度；不把任意 Layout 默认为线性页表，也不声称所有访问字节都由起始字节作仿射扩展得到。

complete_interval_iff_physical_location_and_address_proxy 证明，在源足迹已分配时：

~~~text
相同完整虚拟区间
  ↔ 相同物理起始位置及宽度 ∧ 相同地址 proxy
~~~

正向由相同虚拟起点取得相同物理起点；反向保留地址 proxy 的虚拟起点和物理位置条件的宽度。这里不要求 layout 单射，因此没有排除合法虚拟别名。

morally_strong_iff_alias_aware_physical_specification 将这一比较用于内存操作的全部真实读写分量，并结合[显式 strong/scope 条款](MEMORY_STRENGTH_COHERENCE.md)。它与当前 MemoryOperation.morallyStrong 双向等价：同线程或相互 strong scope、相同访问方法、地址 proxy 兼容、物理位置完整相同全部保留。物理相同而虚拟起点不同的两个访问不会由该接口直接变成 morally strong；它们的顺序仍由既有 alias fence 路线决定。

## 接入实际图

graph_strong_iff_alias_aware_physical_specification 对任意实际 ObservedExecution、任意 rf/co/sc、任意操作编号成立。全部当前 Opcode 的公共访存检查已经证明实际分量完整分配，因此足迹起始地址的映射由 graph_memory_ready 推导。

没有新增 Kernel Pre、Consistent、Complete、layout 单射、指令子集或统一 cause 假设；也没有给不同别名增加直接 moral-strength 边。该结果用于当前完整图中的内存 moral-strength，不覆盖非内存 fence/barrier 的全部分类。

## 保留边界

本次核对物理位置身份与 alias 地址条件在内存 moral-strength 中的联立表达，不认证驱动页表、真实分配/重定位、所有状态空间之间的可实现映射，也不认证跨 proxy 发布通信、隐式完成或整个内存模型的硬件行为包含关系。

公共运行语义、22项约束、原 Kernel PTX/Pre/Post、实际 MoE 组合与异步语义均未修改。当前检查、所有项目定理公理审计及完全相同源码闭包的 artifact 复用见 [validation.json](../validation.json)；完整论文模型仍未完成。
