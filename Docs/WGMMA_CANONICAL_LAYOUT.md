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
