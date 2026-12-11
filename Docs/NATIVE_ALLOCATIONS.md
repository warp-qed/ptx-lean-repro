# 原生分配视图到公共内存布局

原生 host/device 字节入口需要公共 `MemoryEnvironment.layout`，才能把虚拟地址的每个字节映射到初始内存的物理身份。本接口从有限分配视图构造并检查该函数，然后复用现有原生输入解码与同一 PTX 执行模型。

## 输入、检查和真实查表

[NativeAllocations.lean](../Frontend/NativeAllocations.lean) 的 `NativeAllocation` 保存状态空间、64位虚拟基址、字节长度、逻辑 allocation 身份和 allocation 内偏移。它描述一个视图，允许同一 allocation 的子视图或不同虚拟地址别名。物理身份是本模型的逻辑字节身份，不是 CUDA 驱动物理地址编码。

对于视图 r 和地址 a，实际映射为：

```text
contains(r,a) := a.space = r.space ∧ r.base ≤ a.offset < r.base + r.size
physicalAt(r,a) := (r.allocation, r.allocationOffset + a.offset - r.base)
```

构造器先检查每个范围不超过2^64；构造 MemoryEnvironment 时另按 AddressModel 配置检查实际 global/constant/shared/local/param 位宽。两个视图若共享虚拟字节，必须具有相同 allocation 身份及相同虚拟到物理平移量；没有共享字节时允许不同映射。空视图不覆盖字节，不产生重叠约束。地址回绕、超出实际位宽或互相矛盾的映射返回明确错误。

```lean
def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory
    (memory p).addressing (memory p).entryParameters (regions p)
```

该片段是 TwoThreadAdd 的实际调用形式；Elementwise 还显式传入构造固定参数映像所需的 initial。地址窗口和固定参数映像仍由已有接口提供。构造器不生成 Oracle 答案或预期输出，不修改原始 Pre。

## 证明与 Kernel 接入

[NativeAllocationRules.lean](../Frontend/NativeAllocationRules.lean) 证明：成功查表当且仅当存在声明视图覆盖该地址并映射到该物理字节；兼容重叠下查表次序不会隐藏另一个声明。成功构造 MemoryEnvironment 蕴含实际位宽检查、全表有效性及准确布局，且原地址窗口和入口参数映像保持。

| 文件 | 内容 |
| --- | --- |
| [TwoThreadAdd/NativeAllocationProof.lean](../Kernels/TwoThreadAdd/NativeAllocationProof.lean) | 三个各8字节的 global 缓冲区、24字节参数视图；任意原 noWrap/aligned/disjoint 下推导原布局并接入真实输入字节。 |
| [SimpleMegakernel/NativeAllocationProof.lean](../Kernels/SimpleMegakernel/NativeAllocationProof.lean) | counter/x/y 三个各4字节的 global 视图及24字节参数视图；从原范围/不重叠条件构造同一布局，连接实际 counter 输入，不固定 ticket 或输出初值。 |
| [Elementwise/NativeAllocationProof.lean](../Kernels/Elementwise/NativeAllocationProof.lean) | 两个各4N字节的 global 视图、原32字节参数布局；真实 host ABI 仍为28字节。覆盖 N=0，未增添正尺寸条件。 |
| [ScalarMatmul/NativeAllocationProof.lean](../Kernels/ScalarMatmul/NativeAllocationProof.lean) | 动态M×K、K×N、M×N的三个global视图及原40字节参数区；真实ABI36字节，保留空缓冲区例外及K=0。 |
| [MoERouting/NativeAllocationProof.lean](../Kernels/MoERouting/NativeAllocationProof.lean) | 检查共享九缓冲区arena及本启动32字节参数区，连接真实28字节host参数和两块分数数组。 |
| [MoEExperts/NativeAllocationProof.lean](../Kernels/MoEExperts/NativeAllocationProof.lean) | 同一arena及64字节参数区，连接实际60字节host参数、0/1路由及X/W0/W1输入。 |
| [MoECombine/NativeAllocationProof.lean](../Kernels/MoECombine/NativeAllocationProof.lean) | 同一arena及32字节参数区，连接两块N×H输入与原证书。 |
| [MoEPipeline/ArenaNativeAllocationRules.lean](../Kernels/MoEPipeline/ArenaNativeAllocationRules.lean) | 三阶段专用的九个arena视图、原空尺寸/不重叠例外及原globalLayout查表对应；不放入Common。 |
| [MoEPipeline/NativeAllocationProof.lean](../Kernels/MoEPipeline/NativeAllocationProof.lean) | 检查分配后初始化五块外部数组，三个阶段只走实际host参数启动；连接原SAME22历史及独立流入口Pre实例。 |
| [AmpereTiledMatmul/NativeAllocationLayoutProof.lean](../Kernels/AmpereTiledMatmul/NativeAllocationLayoutProof.lean)、[NativeAllocationProof.lean](../Kernels/AmpereTiledMatmul/NativeAllocationProof.lean) | A/B为2字节元素、C为4字节；36字节ABI保留40字节参数存储；逐CTA生成768×warps字节shared视图，保留任意原grid和K=0。 |
| [FlashAttention/NativeAllocationProof.lean](../Kernels/FlashAttention/NativeAllocationProof.lean) | 四块动态Q/K/V/O和48字节参数区；真实Scale与输入编码保持，空缓冲区及原非空key保护不加强。 |
| [HopperMatmulParam/NativeAllocationProof.lean](../Kernels/HopperMatmulParam/NativeAllocationProof.lean) | A/B/C、global参数别名与同一allocation3的显式参数视图，以及单CTA的4624字节shared视图；连接原类型化参数映像，不是opaque描述符字节解码。 |
| [Tests/Frontend/NativeAllocations.lean](../Tests/Frontend/NativeAllocations.lean) | 检查子分配偏移、兼容重叠、虚拟别名、冲突拒绝、空视图及32/64位越界拒绝。 |
| [native-allocation-check.json](../References/native-allocation-check.json) | 绑定十个独立 Kernel 的分配视图、MoE顺序入口、通用规则和回归的实际源码闭包及检查范围。 |

`layout_matches`、`Arena.native_layout_matches` 及各 `checked_memory_matches` 中的逐地址比较连接新查表函数与原模型布局；检查成功由原有范围、位宽和兼容性条件推出。构造后的环境交给各自已有的源入口：九个实际字节入口使用 `decodeNativeInputSourceLaunch`；Hopper 的 `decode` 使用 `decodeSourceLaunch` 与原类型化初始映像；MoE组合分别使用实际阶段的host参数入口。它们再连接原 Pre 下的全称正确性与同一个候选的 Consistent/Complete 存在性。独立 `pre_satisfiable` 只使用输入初始化、源启动及合法参数实例，不调用最终正确性或非空洞性结论。

MoE的九缓冲区结构属于这一个应用组合，保存在 `Kernels/MoEPipeline/` 并由三个阶段复用。`Arena.native_layout_matches` 对任意地址比较实际分配表查找和原arena布局；有效性只使用原 `Arena.Valid`，空视图不增加正尺寸条件。每个阶段另加自己的参数存储，28/60/32字节实际ABI与32/64/32字节参数分配范围分别保留。

组合入口先检查arena，再初始化Score0/Score1、X、W0/W1五块外部数组。随后三个 `decodeRouting` / `decodeExperts` / `decodeCombine` 对任意阶段输入映像检查本次分配视图并执行原host参数解码；不把Route/E0/E1/Y重新当作输入编码。原共同 `SequentialTrace`、资源计划、全称输出及同一个Consistent/Complete存在性见证保持。

Ampere的shared表对任意原grid逐CTA构造视图：CTA身份保留device/grid、cluster编号等于block编号，物理逻辑身份为4+block；长度为768×warps。原warps上限用于证明32位shared地址范围，不把grid限制为演示值，也不合并不同CTA的shared空间。两个输入保留binary16及原行/列主序，K=0和空输入例外保持。

Hopper的global参数别名与显式kernelParam视图均映射到原allocation3；参数窗口的全部原始padding保留，shared区域为4624字节、原32位shared地址模型。`source_launch`、全称Post、同候选Consistent/Complete和独立Pre实例从原类型化参数映像衔接；它不证明CUDA驱动生成的128字节opaque编码、实际物理分配来源或任意host字节解码。

## 范围与剩余义务

上述十个独立 Kernel 的分配视图和 MoE顺序入口使用与原布局相等的有限表。仍未证明 CUDA 驱动真实 allocator/relocation、实际窗口和 allocation 身份来源、任意更大分配表的 frame/重定位传递、跨启动释放与重新分配生命周期。Hopper 的接口仍接收满足原 Pre 的类型化参数/描述符映像；九个实际host/device字节入口与这一类型化入口分别记录，不能据此声称十个原生字节ABI均已认证。运行语义、22项约束、原 PTX/Pre/Post 和异步协议保持；完整论文/ISA/硬件语义认证不由此推出。当前 Lean 检查与 artifact 复用范围以 [validation.json](../validation.json) 为准。
