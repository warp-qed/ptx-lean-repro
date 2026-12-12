# WGMMA canonical layout：坐标、元素和字节单位

本页核对 [PTX9.4 §9.7.17.5.1.2.1.3](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-warpgroup-level-canonical-layouts) 的 canonical layout 表，与当前公共地址函数的 **swizzle 前偏移**。来源使用仓库固定的 CUDA13.4.2 文档；来源哈希见 [参考记录](../References/wgmma-pattern-reference-basis.json)。当前检查结果以 [validation.json](../validation.json) 为准。

## 需要证明什么

执行器最终需要字节地址，但规范用 CuTe 的分层坐标和步长描述矩阵。仅证明代码里某个地址公式等于它的另一种展开，还没有核对坐标和单位是否来自规范表格。

[WgmmaCanonicalSpecification](../Common/Proof/Correspondence/WgmmaCanonicalSpecification.lean) 因此单独记录表格的两条坐标轴，再证明：

```text
规范表格的元素偏移 × 每元素字节数
    = 当前 wgmmaCanonicalByteOffset 的字节偏移
```

本模块是公共模型的规格与对应证明，没有新建执行器或 Consistent。

## 三种单位

令 B 为每元素字节数，T=16/B。本项覆盖当前地址层表示的 B=1、2、4。leadingElements 和 strideElements 分别为 LBO、SBO 换算成元素后的步长。

| 表示 | 单位 | 换算 |
| --- | --- | --- |
| descriptor 的 leading/stride 字段 | 16字节编码单位 | 字段值 ×16 = 字节步长 |
| canonical CuTe 坐标轴步长 | 元素 | 字节步长/B |
| 公共访存地址及 swizzle 输入 | 字节 | 元素偏移 ×B |

因此，一个 descriptor 字段单位等于 T 个元素。不能把字段值直接当元素偏移，也不能把16字节误当16位。真实字段最多14位；wgmma_descriptor_offset_byte_units 同时证明换算不会因64位取模隐藏溢出。

## 逐项记录规范坐标轴

WgmmaCuTeAxis 记录两个内层维度和一个外层维度。写成 (a,b;s0,s1,s2)，其元素偏移为：

```text
(i mod a) ×s0 + ((i/a) mod b) ×s1 + (i/(a×b)) ×s2
```

表内 L=leadingElements、S=strideElements：

| Major | 模式 | mn 坐标轴 | k 坐标轴 |
| --- | --- | --- | --- |
| MN | none | (T,1;1,T,S) | (8,1;T,0,L) |
| MN | 32B | (T,2;1,T,L) | (8,1;2T,0,S) |
| MN | 64B | (T,4;1,T,L) | (8,1;4T,0,S) |
| MN | 128B | (T,8;1,T,L) | (8,1;8T,0,S) |
| K | none | (8,1;T,0,S) | (T,1;1,0,L) |
| K | 32B | (8,1;2T,0,S) | (T,2;1,T,2T) |
| K | 64B | (8,1;4T,0,S) | (T,2;1,T,2T) |
| K | 128B | (8,1;8T,0,S) | (T,2;1,T,2T) |

大小为1的中层维度不贡献偏移。K-major swizzled 的 k 轴把规范的第二层继续按2分解，保留相同的 T 步长；合并后就是连续元素坐标 k。规范中的外层 m/k 没有在本定理里固定为某个矩阵大小。

## 对应证明如何接入实际地址

wgmma_canonical_byte_offset_eq_ISA 量化任意非负 L、S、mn、k，并覆盖全部上述模式、两种 major 和三种元素大小，证明元素表格与字节实现相等。

wgmma_descriptor_canonical_offset_eq_ISA 进一步把任意真实 descriptor 的两个14位步长字段接入这一等式，不增加 Kernel Pre 中的整除、矩阵范围或 base=0 前提。

wgmma_operand_address_eq_ISA_canonical 将结果接到实际 wgmmaOperandByteAddress：先做一次元素到字节换算，再保留现有 start、完整 base 字段及字节级图案置换。该公共函数已由 [相位与实际读取绑定](WGMMA_PATTERN_PHASE.md) 连接到 wgmmaSharedRead 的成功结果。

## 验收边界

本项核对 canonical **偏移**、坐标轴和单位；没有由此认证非零 base 的独立硬件含义、任意原始描述符的合法性、producer 的实际共享内存布局或完整访问分解。

B=1、4 的地址层对应不表示执行后端新增这些 WGMMA dtype。指令准入、限定符、矩阵形状、数据事件、完成协议、原 Kernel PTX/Pre/Post 和22项公共约束均保持原实现。没有新增异步程序、Observer 输出证明或存在性见证。完整论文模型仍未完成。

## 与实际 TMA 生产者的匹配

[WgmmaTmaLayoutCorrespondence](../Common/Proof/Correspondence/WgmmaTmaLayoutCorrespondence.lean) 将地址层对应继续连接到生产者。当前TMA使用绝对地址置换，WGMMA使用编码图案原点；相同模式名称并不足以保证二者一致。

令 P 为该模式的重复周期，O=128×descriptor.base。`wgmma_absolute_producer_phase_iff` 对完整地址函数证明：

```text
∀ start offset,
  WgmmaAddress(mode, base, start, offset) = Swizzle(mode, start+offset)
    ⇔ O mod P = 0
```

Lean中的周期条件使用低8/9/10位相等表示；none模式不改变地址。证明量化任意64位start/offset，只有模式和3位base字段作有限内核检查，不采样矩阵地址，也不把模型的base字段统一限制为零。此项比较当前两个公共地址解释，未独立认证任意非零base的硬件含义或原始描述符合法性。

对于K-major、每元素2B、行宽等于swizzle宽度W的行主序生产者，八行stride=8W时：

```text
canonical byte offset = row×W + 2×column
                       = (row×boxWidth+column)×2
```

`wgmma_tma_row_major_address` 由此对32B/64B/128B三种模式推导TMA/WGMMA地址相等，leading字段保持任意。条件明确描述这一生产者布局族，不是对其他合法布局的拒绝，也不是Kernel Pre或一致性模型的新约束。

`MachineState.tma_element_wgmma_footprint` 从实际成功TMA元素求值恢复真实异步写入，再连接同CTA任意线程的实际成功WGMMA读取。in-bounds与OOB零填充均保留，源/目的Oracle各自任意；两者的空间、基址和完整宽度一致。该结论适用于2B生产者元素和现有half读取，不据此新增dtype准入。它不选择RF、不规定读取值，也不从地址相等推出因果/可见性或完成。

[Hopper的实际布局接入](../Kernels/HopperMatmulParam/ProducerConsumerLayoutProof.lean) 使用原Pre、Complete和真实issue，恢复其两套A/B描述符，并由公共桥接推出原TMA地址关系；没有新增布局前提。原全称正确性、联合非空洞性和Pre可满足性证书保持。

MN-major 的满行宽局部布局及任意LBO/SBO的双外层分块现按下节核对；未满swizzle行宽生产者、其他完整生产者布局、任意原始描述符合法性、完整访问分解，以及非零图案原点的独立规范对应仍需审核。当前源码闭包与检查范围见 [wgmma-tma-layout-check.json](../References/wgmma-tma-layout-check.json)。

## MN-major：物理生产者坐标交换

[WgmmaMnTmaLayoutCorrespondence](../Common/Proof/Correspondence/WgmmaMnTmaLayoutCorrespondence.lean) 复用上节相位判据及固定 ISA canonical 表。对MN-major消费者，TMA物理行沿MN方向，物理行号为k。每元素2B、满行宽W、八行stride=8W且0≤mn<boxWidth=W/2时：

```text
canonical(MN-major, mn, k) = k×W + 2×mn
                         = (k×boxWidth+mn)×2
```

这里k和leading字段任意；MN范围明确限定在这一物理行内。`wgmma_tma_column_major_address` 将上述偏移接到任意实际描述符start/base和既有相位条件，证明与TMA的 `sharedByte(start,k×boxWidth+mn)` 相同，不把MN-major误套到K-major的 `(mn,k)` 线性化。

`MachineState.tma_element_wgmma_column_major_footprint` 从实际成功 `tmaElementStep` 恢复异步写入，并连接同CTA任意消费者的真实 `wgmmaSharedRead(...,transpose=true,...)`。in-bounds和OOB零填充均保留，两个Oracle各自任意；只证明空间、基址和完整宽度相同，不选择值、RF或cause，也不从地址相等推出完成/可见性。

这是对现有模型的实际生产者布局比较，不是新增异步程序、观察规则或存在性见证。MN范围和布局条件描述本项覆盖的生产者族，不修改指令准入或任何Kernel Pre；任意LBO/SBO的多MN/K原子块由下节继续连接；部分行宽及独立硬件语义仍未认证。

## MN-major：任意 leading/stride 的双外层分块

[WgmmaMnTileLayoutCorrespondence](../Common/Proof/Correspondence/WgmmaMnTileLayoutCorrespondence.lean) 去掉上一节布局族的“MN只在第一面板内”和“stride=8W”限制，保留两个真实descriptor步长。规范的32B/bf16示例使用 LBO=256B、SBO=512B；64B/bf16示例使用 LBO=512B、SBO=1024B，都需要跨两个方向的原子块。

令 W 为swizzle行宽、Q=W/2为每行half元素数，L/S为已解码的leading/stride字节数。把消费者坐标拆为：

```text
p = mn / Q       m = mn % Q        -- MN的外层面板和面板内位置
q = k / 8        r = k % 8         -- K的外层块和块内位置

canonical byte offset = p*L + q*S + r*W + 2*m
TMA tile destination  = descriptor.start + p*L + q*S
TMA local element     = r*Q + m
```

因此每个 `8×Q` TMA块可放在对应的实际共享内存起点，再由同一个原descriptor读取；无需重编码或修改descriptor。`wgmma_tma_mn_tile_address` 量化任意mn/k和任意L/S，复用原相位条件，证明两个实际地址函数相同。它没有给L/S统一指定某个数值，也没有假设所有生产者都是一张连续的整矩阵。

`MachineState.tma_tile_wgmma_mn_footprint` 从一次完整成功的实际 `tma2DElements` 取出对应元素及其真实写入，使用已有的fold可达性证明保证事件保留在最终列表中，再连接任意同CTA消费者的成功 `wgmmaSharedRead`。块内范围由商余数与实际八行传输大小推导；in-bounds和OOB零填充、独立的两个Oracle均保留。

这些结论只确定同一个元素的完整虚拟footprint，不确定RF、数值或可见性，也不替代完成协议。原Pre/Post、指令准入、统一22项和运行语义均未变化，没有新增异步测试程序、Observer证明或存在性见证。未满行宽生产者、任意原始descriptor合法性与非零base的独立硬件含义仍需审核；这项局部对应不等于完整模型认证。
