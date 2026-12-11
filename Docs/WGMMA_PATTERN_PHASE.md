# WGMMA 的非零 base：编码、重复相位与实际读取

本页记录非零 base 的数学核对及其边界。参考 [PTX9.4 矩阵描述符格式](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-warpgroup-level-matrix-shared-memory-layout-matrix-descriptor) 与固定 CuTe 源码；具体来源、哈希及参考实现范围见 [来源记录](../References/wgmma-pattern-reference-basis.json)。当前验证状态以 [validation.json](../validation.json) 为准。

## 起点与单位

三个量必须分开：

| 量 | 含义与单位 |
| --- | --- |
| descriptor.start | 编码后的矩阵起始地址字段，解码单位是16字节 |
| patternStart | swizzle 重复图案起点，使用字节地址 |
| descriptor.base | 图案的128字节行相位，3位；不能当成加到矩阵指针上的字节偏移 |

固定 ISA 的重复周期分别为：32B模式256字节、64B模式512字节、128B模式1024字节。图案起点位于相应周期边界时，base 必须采用零；其余情况采用 (patternStart >> 7) & 7。不能省去边界分支：例如64B模式的 patternStart=512 得到零，而裸位提取得到4。

固定 CuTe 构造器使用 raw_pointer_cast 后的地址并右移4位，且 base_offset 固定为0；swizzle_ptr 在解引用时才应用地址置换。这能核对零偏移的指针含义。固定 TensorLean 代码也在 WGMMA 执行时拒绝非零 base。因此两者没有提供非零 base 的完整实现依据。

## 完整字段的逐字节公式

当前公共地址解释为：将矩阵起始地址加上 canonical byte offset，再以解码的图案原点应用 swizzle。[WgmmaPatternPhaseRules](../Common/Proof/Execution/Collectives/WgmmaPatternPhaseRules.lean) 将其展开为不调用原置换函数的行/sector表达。

令 a 为 start+offset 的64位结果，b 为3位 base，mask 依次为0、1、3、7：

```text
phase   = ((a >> 7) - zeroExtend(b)) & mask
address = a XOR (phase << 4)
```

减法按64位位向量计算，随后取模式相位位，因此覆盖起点之前的地址及循环回绕。它不是把 base 与原始行号做 XOR。wgmma_address_eq_row_phase 对全部 base、start 和 offset 证明等价，未把 base 限制为零。wgmma_operand_address_eq_row_phase 将公式连接到所有当前 element size、两种 major order 和任意坐标的公共描述符地址函数。

这是对当前相对图案解释的完整代数验证；相减相位在硬件中的独立对应仍不能只靠这项等价来断言。

## 编码为什么只需保存一个相位代表

wgmma_pattern_origin_periodic 证明：两个原点在相应周期的低位上相同，整个地址置换函数就相同；不只是在图案起点处相同。

wgmma_encoded_origin_row_residue 保留 ISA 的边界分支，证明128×base 与 patternStart 所在的128字节行起点具有相同周期余数。对128字节对齐的图案行原点，wgmma_encoded_origin_residue 与 wgmma_address_eq_encoded_pattern 进一步证明：使用解码代表128×base，与使用完整原点地址，得到同一个地址函数。图案原点可以在第一个重复周期之后。

这里的对齐和编码关系是该表示对应的明确前提，没有写进 Kernel Pre、Consistent 或准入。未编码的低7位不能从3位字段恢复，不能宣称这个字段独立恢复任意字节原点。

## 与公共读取相连

MachineState.wgmmaSharedRead_row_phase_binding 从公共 wgmmaSharedRead 的实际成功结果推导：

- 地址解析使用上述完整字段的相位公式。
- 返回 footprint 的空间、起始地址和大小来自原 makeMemoryAccess。
- payload 保持原 Oracle 读入值的 realBytes 编码。
- 所有实际读取字节继续通过原 allocation 检查。

该定理量化任意 Oracle、query、描述符、transpose 和坐标，不指定读取值。同步与 WGMMA 完成协议继续负责数据可见性；本项没有添加 issue→可见性边，也没有建立新的 Observer 或存在性见证。

## 证明检查方式与回归

证明直接使用 [BitVectorPerturbation](../Common/Proof/Values/BitVectorPerturbation.lean) 的高位消去和低位 mask 引理。先证明低7位 XOR 引起的64位差值只依赖低7位，再消去相对图案原点引入的高位加减；有限位比较及自然数商余数负责相位对应。全部证明由 Lean 内核检查，未引入编译计算公理、SAT 证书接受假设或额外模型前提。最终公理依赖仍须由全项目 Audit 判定。

[WgmmaPatternPhase](../Tests/MemoryModel/WgmmaPatternPhase.lean) 检查后续行的非零相位、原点之前的循环相位、较小模式的高 base 位等价、边界编码例外、真实 encode/fields 解码与两种 major order，以及后续周期的完整地址函数等价。这些是描述符/地址层回归，不是 GPU 测量或完整 Kernel 候选。

## 未完成的独立对应

本次没有将上述代数等价冒充完整硬件对应。仍需核对：规范中的非零图案起点如何对应实际 producer 的共享内存布局、任意原始描述符的合法性，以及相关访问分解。当前相对原点解释的依据和限制明确保留；不能据参考实现只支持零偏移就缩小本项目要求。

公共运行语义、原 Kernel PTX/Pre/Post、22项约束、异步数据事件与完成规则均未改变。完整论文模型仍未完成。

[实际TMA生产者布局桥接](WGMMA_CANONICAL_LAYOUT.md#与实际-tma-生产者的匹配)已明确绝对swizzle与相对图案原点的匹配相位，连接三种K-major满行布局及真实读写footprint，并接到Hopper原Pre下的实际描述符；没有扩大任意非零base硬件认证的结论。
