# WGMMA 实际事件、匹配与输入协议

本页将当前 dense half/BF16→f32 m64nNk16 的整组 WGMMA 约束，与实际事件及明确列出的匹配条件双向比较，连接同一统一候选和真实 run。参考固定 [PTX9.4 §9.7.17.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-warpgroup-level-matrix-multiply-accumulate-operation-using-wgmma-mma-async-instruction) 与 [§9.7.17.7](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-wgmma-proxy-operations)。这不是完整 ISA 或硬件行为包含证明。

## 文件和阅读顺序

| 文件 | 职责 |
| --- | --- |
| [WgmmaProtocolSpecification](../Common/Proof/Correspondence/WgmmaProtocolSpecification.lean) | 在真实事件处表达 issue、控制、shared读取、集体成员、描述符一致性、异步身份，以及全部七项 group/source 和三项 control 规则。 |
| [WgmmaProtocolCorrespondence](../Common/Proof/Correspondence/WgmmaProtocolCorrespondence.lean) | 逐事件及逐字段双向比较原 selector/匹配/输入绑定，保留所有 payload 字节。 |
| [WgmmaProtocolContextRules](../Common/Proof/Correspondence/WgmmaProtocolContextRules.lean) | 组合已核对的寄存器条件和坐标矩阵结果，双向比较原完整 WgmmaProtocol，并连接同一 single/stream 的原22项见证。 |
| [WgmmaProtocolExecutionRules](../Common/Proof/Correspondence/WgmmaProtocolExecutionRules.lean) | 从实际完整统一run恢复真实issue记录和匹配，将条件矩阵结果连接到真实下一状态的目的寄存器。 |
| [WgmmaActualOperandRules](../Common/Proof/Execution/Collectives/WgmmaActualOperandRules.lean) / [WgmmaRecordExecutionRules](../Common/Proof/Execution/Collectives/WgmmaRecordExecutionRules.lean) | 复用的成功evaluator操作数读取及实际run记录来源；未另外编写解释器。 |
| [wgmma-protocol-check.json](../References/wgmma-protocol-check.json) | 当前结论、边界和完整传递源码闭包。 |

## 一个集体到底匹配什么

`IssueAt` 和 `ControlAt` 直接要求实际 event? 中存在对应的 program-origin 事件，不调用原查询 helper。`Member` 展开共同CTA、warp编号除4相同，以及128线程组内lane的算术编号。

每个实际 WGMMA 都需要128个真实、已启动成员；成员保留共同generation、静态PC、format、A输入形式、B描述符、transpose与符号限定符。shared A 还要求其实际描述符和transpose相同，不能将shared/register两种编码混为一组。寄存器名不是跨lane数据值一致性的假设；scale-d保留各lane自身取值，不新增统一scale-d条件。

七项group/source规则分别为形式、全体成员、同线程/代际唯一性、po下代际递增、实际异步issue身份、shared A源读取及shared B源读取。三项control规则分别为完整会合、同线程/代际唯一性、po下代际递增；control的PC和kind也必须匹配，因此wait_group的立即数不会被任意替换。

## shared 输入不是额外给定的矩阵

`Issued` 将实际WGMMA记录与真实asyncIssue绑定：线程、动态指令、agent0身份及WGMMA完成family全部保持。

`InputRead` 直接要求原始事件中的异步memory操作，保留实际issuer、weak/async属性、load类别、无写入、当前CTA的shared空间、实际基址、format宽度，以及全部读取payload字节。A使用已核对的分段坐标，B继续用原逻辑shared读取分工；该分工不声称是硬件B寄存器布局。shared地址仍由原公共descriptor地址函数产生，相关坐标/单位/布局对应见[矩阵片段](MATRIX_FRAGMENTS.md)和[canonical布局](WGMMA_CANONICAL_LAYOUT.md)。

## 接入同一个 Consistent 和实际执行

`full_rules_iff` 同时比较group/source、control和有条件结果规则；结果条件保留整体noMixed、真实寄存器fence/wait安全及实际输入未taint。它不无条件确定Oracle结果，不从issue单独推出数据可见。

`CandidateConstraints.paper_wgmma` 与 `Consistent.paper_wgmma` 保留同一个原22项见证。流使用实际共同图和既有逐启动协议视图；rf/co/cause不会按指令或启动重新挑选。

`constraints_completed_run_paper_wgmma` 从真实完整run、真实fetch及原evaluator成功证据取得实际issue记录与匹配。下一状态的目的寄存器确实保存同一记录的Oracle结果；只有上述全部同步条件成立时，才约束这组结果为[已核对坐标下的矩阵乘加](MATRIX_FRAGMENTS.md#wgmma片段坐标与有条件的矩阵结果)。矩阵输入条件可由实际片段构造，不是Kernel Pre中的期望输出假设。

## 仍保留的义务

当前全部协议字段及其实际执行连接已经比较，运行语义、原Kernel PTX/Pre/Post、22项约束及全部异步实现保持。参考表达仍沿用原逐元素访问分解、descriptor地址函数和底层shared/proxy/字节因果规则；它们各自的局部对应不合并为完整ISA或硬件包含认证。其余dtype/形状、完整访问粒度/收敛、原始descriptor合法性和未完成的公共机制仍待审核。当前检查状态见 [validation.json](../validation.json)。
