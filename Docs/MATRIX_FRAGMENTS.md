# 矩阵片段与实际来源：ldmatrix / MMA / WGMMA

本页比较当前支持的m8n8.b16 ldmatrix和dense f16/bf16→f32 mma.m16n8k16。固定规范分别为[PTX ISA9.4 §9.7.16.5.15](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#warp-level-matrix-load-instruction-ldmatrix)和[§9.7.16.5.8](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#matrix-fragments-for-mma-m16n8k16-with-floating-point-type)。当前源码检查范围见[validation.json](../validation.json)；不以局部坐标比较替代完整ISA/硬件认证。

## 文件与依赖

| 文件或模块 | 作用 |
| --- | --- |
| [LdMatrixTypes](../Common/PTX/Syntax/LdMatrixTypes.lean) | 原x1/x2/x4、transpose、行地址供应lane与列坐标；保留已有正向坐标引理。 |
| [LdMatrixProtocol](../Common/PTX/MemoryModel/Protocols/LdMatrixProtocol.lean) | 原实际warp分组、generation、限定符、行对齐与地址来源约束；不假设各行连续。 |
| [LdMatrixDataRules](../Common/Proof/Execution/Collectives/LdMatrixDataRules.lean) | 从真实成功evalLdMatrix恢复control、读事件、地址与原协议来源；目标相关全lane地址检查保持。 |
| [LdMatrixSpecification](../Common/Proof/Correspondence/LdMatrixSpecification.lean) | 从每个矩阵元素反推唯一接收lane/half，并连接真实consumer/supplier和成功解释器的实际读取地址。 |
| [LdMatrixProtocolCorrespondence](../Common/Proof/Correspondence/LdMatrixProtocolCorrespondence.lean) | 六项匹配条件的实际事件表达、双向比较、供应者唯一性、真实2B弱读分类和同一single/stream见证接入。 |
| [MmaProtocolCorrespondence](../Common/Proof/Correspondence/MmaProtocolCorrespondence.lean) | 五项匹配条件的实际warp表达；以实际输入构造三块矩阵，双向比较原结果规则与ISA坐标乘加并接入统一见证。 |
| [MmaFragments](../Common/PTX/Base/Layouts/MmaFragments.lean) | 原A/B/C坐标、Owner及既有覆盖/唯一性证明；本次复用这些证明。 |
| [MmaTypes](../Common/PTX/Syntax/MmaTypes.lean) / [MmaProtocol](../Common/PTX/MemoryModel/Protocols/MmaProtocol.lean) | 原实际输入片段汇集、矩阵乘加表达和真实匹配warp中的结果约束。 |
| [MmaFragmentSpecification](../Common/Proof/Correspondence/MmaFragmentSpecification.lean) | 按ISA分段公式定义参考坐标，比较原代数坐标，并连接原矩阵乘表达及原协议结果。 |
| [MmaExecutionRules](../Common/Proof/Execution/Collectives/MmaExecutionRules.lean) | 既有从完整实际run和统一Consistent到实际MMA事件、匹配warp及结果寄存器的连接；未另写解释器。 |

## ldmatrix：从元素反查实际来源

对一个矩阵的物理源坐标(row,column)，非转置时接收lane为4×row+⌊column/2⌋、half为column mod2；转置时交换row和column的角色。矩阵编号决定目标寄存器及行地址供应者8×matrix+row。

`cell_selected`对所有x1/x2/x4、两种transpose和所有元素证明该逆映射确实选中原位置；`consumer_unique`证明相应lane/half唯一。它们补充原正向坐标，不重复旧引理。`cell_has_actual_consumer_and_supplier`进一步从原LdMatrixProtocol恢复实际接收者和供应者事件。`eval_cell_source`在真实成功evalLdMatrix的同一协议图中，把该关系连接到实际scalar read的空间和基址，即真实行地址加2×column。

每行地址仍来自对应lane的实际操作数，可以独立布置，未引入共同stride或连续行假设。sm_75全lane地址义务沿用原目标规则；其他未表示形状、dtype或打包格式不因此获得准入。

## MMA：ISA分段公式与原乘加规则

ISA对A、B和C/D的分段坐标，与原实现中除法/余数形式逐项比较。`a_correspondence`、`b_correspondence`、`c_correspondence`通过Lean内核检查完整固定形状的全部lane/element；没有使用native evaluator或外部求解器。

`expected_is_isa_product`复用原覆盖/Owner和矩阵乘证明，将实际输入片段按这些参考坐标汇集；`protocol_isa_result`只在真实匹配warp成立时使用原结果规则。描述片段输入的条件是公共派生定理的参数，不能自动当作某个Kernel的Pre或把结果Oracle假设为正确。应用仍须从实际轨迹和输入来源证明这些条件。

## 证据边界

本次只补共享派生证明；公共执行器、内存事件分解、22项约束、原Kernel PTX/Pre/Post和异步协议均未修改。两类矩阵指令不因此获得额外内存SW。所列坐标、元素覆盖、实际地址来源与既有乘加规则的连接已检查；完整访存粒度、调度/收敛、所有dtype/形状、IEEE数值误差及硬件包含关系仍未认证。项目完整模型标志保持false。

## 完整匹配记录与统一候选

`PaperLdMatrix.FullRules` 比较原六项匹配字段：形式、实际供应行对齐、全warp会合、同lane/generation唯一性、代际顺序和数据地址来源。静态PC、x1/x2/x4、transpose和格式必须在组内一致，但不要求各lane的动态指令计数相同。`RowAddress` 直接使用8×matrix+row的供应lane和2×column的字节偏移；转置交换源行列。`group_ids_unique` 证明同一实际图中两个合格组不能为相同lane/generation选择不同供应事件。

`eval_read_components` 从任意成功evalLdMatrix恢复实际读取和验证条件：每个分量位于执行CTA的shared空间，宽2B且按2B对齐，属性为原弱generic读取，不被公共strongRead/strongWrite分类器当成强操作。供应行的16B对齐和四个线程读取一行，并不推出整行单拷贝原子性。该结论检查当前实际事件；没有证明所有硬件读取分解与该图的完整包含关系。

`PaperMma.FullRules` 比较原五项字段：形式、实际全warp会合、同lane/generation唯一性、代际顺序和结果。`Result` 将输入片段放在已核对的ISA坐标上，写出实数矩阵乘加。`result_iff` 的逆向使用原owner/覆盖/唯一性证明，从任意实际A/B/C片段构造三块输入矩阵；因此矩阵条件并非无法满足的前提，不会靠空洞蕴涵放过任意结果Oracle。浮点仍遵循论文实数抽象，不加入IEEE舍入承诺。

两者的 `rules_iff` 均保留整个匹配记录，`CandidateConstraints.paper_ldmatrix` / `paper_mma` 和相应 `Consistent` 定理使用同一见证。在顺序历史中仍经过原 `forEachProtocol` 启动视图，不挑选另一组rf/co/cause或另设局部一致性过滤。公共解释器、22项约束、原Kernel规约和异步语义保持；完整收敛/调度、其余形状/dtype、访问分解与ISA包含关系仍待审核。当前检查范围及源码闭包见 [matrix-protocol-check.json](../References/matrix-protocol-check.json)。

## WGMMA：片段坐标与有条件的矩阵结果

[WgmmaFragmentSpecification](../Common/Proof/Correspondence/WgmmaFragmentSpecification.lean) 对当前 dense m64nNk16、half/BF16 输入及 f32 累加器范围比较分段坐标和原代数坐标；参考为固定 [PTX9.4 §9.7.17.5.1.1.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-warpgroup-level-matrix-fragment-wgmma-64n16)。N 量化为当前全部形状8、16、…、256，lane 是128线程组内编号，不限定某个 Kernel。

对于累加器标量编号 e，坐标直接表达为：

```text
row    = 16*(lane/32) + (lane%32)/4 + (if e%4<2 then 0 else 8)
column = 8*(e/4) + 2*(lane%4) + e%2
```

A 的八个标量另按四个 packed 寄存器的低到高顺序表达；其分段坐标逐元素比较。B 位于 shared memory，仍使用原逻辑读取分工；该分工不是硬件 B 寄存器布局。实际 shared 地址、描述符和来源读取继续由原协议约束。

[WgmmaResultCorrespondence](../Common/Proof/Correspondence/WgmmaResultCorrespondence.lean) 将原 `wgmma64Expected` 与这些坐标下的带符号 A×B 加 C 双向比较，保留每个 lane 的 scale-d、negateA/negateB。反向证明直接从任意实际片段构造 A/B/C，并用原 Owner 唯一性证明全部输入条件，因此结果表达不会因不存在相容输入矩阵而空洞成立。

`GuardedRule` 保留原完整计算条件：真实 group 匹配、整体 noMixed、实际寄存器 fence/wait 安全，以及实际源读取未 taint。它没有无条件约束 Oracle D。`CandidateConstraints.wgmma_coordinate_result` 和 `Consistent.wgmma_coordinate_result` 使用同一 single/stream 的原22项见证和 cause；未另选局部合法性，也未把片段条件加进 Kernel Pre。

本项仅认证上述坐标/算术表达与现有有条件结果规则的对应，不认证完整会合/寄存器/完成协议、IEEE 舍入、访问分解、原始描述符合法性或硬件包含关系。公共运行语义和已有证书保持；检查闭包见 [wgmma-result-check.json](../References/wgmma-result-check.json)。

[WGMMA 寄存器前缀与完成组](WGMMA_REGISTERS.md)已比较真实run/tick访问、A/累加器保护、同形状累加链例外、首个提交及包含空组的完成计数，并连接同一原22项single/stream见证的有条件矩阵结果。实际fetch/足迹和动态指令编号已连接；集体匹配、完整shared/proxy协议、访问分解和硬件包含仍待审核。

[WGMMA实际事件与整组协议](WGMMA_PROTOCOL.md)已比较全部七项group/source、三项control及有条件结果规则，保留同一single/stream的原22项见证；真实完整run已连接实际issue/匹配和下一状态目的寄存器。原访问分解、地址函数、shared/proxy及底层字节规则仍沿用，完整ISA/硬件包含与其余必要机制仍未认证。
