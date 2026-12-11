# 矩阵片段与实际来源：ldmatrix / MMA

本页比较当前支持的m8n8.b16 ldmatrix和dense f16/bf16→f32 mma.m16n8k16。固定规范分别为[PTX ISA9.4 §9.7.16.5.15](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#warp-level-matrix-load-instruction-ldmatrix)和[§9.7.16.5.8](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#matrix-fragments-for-mma-m16n8k16-with-floating-point-type)。当前源码检查范围见[validation.json](../validation.json)；不以局部坐标比较替代完整ISA/硬件认证。

## 文件与依赖

| 文件或模块 | 作用 |
| --- | --- |
| [LdMatrixTypes](../Common/PTX/Syntax/LdMatrixTypes.lean) | 原x1/x2/x4、transpose、行地址供应lane与列坐标；保留已有正向坐标引理。 |
| [LdMatrixProtocol](../Common/PTX/MemoryModel/Protocols/LdMatrixProtocol.lean) | 原实际warp分组、generation、限定符、行对齐与地址来源约束；不假设各行连续。 |
| [LdMatrixDataRules](../Common/Proof/Execution/Collectives/LdMatrixDataRules.lean) | 从真实成功evalLdMatrix恢复control、读事件、地址与原协议来源；目标相关全lane地址检查保持。 |
| [LdMatrixSpecification](../Common/Proof/Correspondence/LdMatrixSpecification.lean) | 从每个矩阵元素反推唯一接收lane/half，并连接真实consumer/supplier和成功解释器的实际读取地址。 |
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
