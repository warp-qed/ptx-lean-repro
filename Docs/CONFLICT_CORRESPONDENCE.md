# 冲突定义与实际访存事件的对应

固定依据为 [PTX ISA9.4 §8.2.1、§8.7.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#morally-strong-operations-conflict-and-data-races)。规范通过虚拟地址区间定义重叠；两个重叠操作中至少一个为写入时，两者冲突。rf/co 等模型关系则按物理字节索引。这两个表示之间需要连接，不能仅因定义形式相似就认定一致。

## 对应结论

[ConflictSpecification](../Common/PTX/ConflictSpecification.lean) 独立定义：

```text
VirtualConflictSpecification g x y :=
  x ≠ y ∧ virtualOverlap g x y ∧ (x 有写入分量 ∨ y 有写入分量)
```

对给定 x、y，若这两个操作形状合法，且其读写分量的每个虚拟字节均有物理映射，则：

```text
g.conflict x y ↔ VirtualConflictSpecification g x y
```

合法形状保证同一原子操作的读写分量覆盖同一区间。反向证明选择真实重叠地址，再用映射获得物理字节，构造现有物理字节冲突。无需映射单射，也不要求图中其他操作满足额外前提。该证明没有修改 conflict、CandidateConstraints 或 Kernel Pre。

## 连接解释器实际事件

[ConflictEventRules](../Common/PTX/ConflictEventRules.lean) 从公共解释器成功执行的普通标量 load/store 推出：实际事件位置存在对应操作，该操作形状合法，且其全部访存字节已经映射。映射来源是实际 makeMemoryAccess 的检查，不是用户需要另行假设的正确 Oracle 或输入条件。图与执行环境采用相同 layout 的等式仅对齐两种表示。

evalStore_load_conflict_iff_virtual 将上述等价直接用于同一个实际执行图中的成功 store/load 两条指令。其前提保留实际 eval 成功结果及事件在图中的位置，不另设解释器。该结论尚未推广至每一种原子、向量分量及异步事件来源。

[ConflictMapping](../Tests/MemoryModel/ConflictMapping.lean) 检查映射前提的必要性：一个刻意没有任何物理映射的关系级图仍有虚拟冲突，却没有物理字节冲突。另一个结论证明成功 makeMemoryAccess 必有映射字节，因此不会产生这种完全未映射访问。这个反例是非法关系组件边界，不是可执行 PTX、完整 Consistent/Complete 候选或 GPU 行为。

## 字节 race 与操作投影的比较

[RaceSpecification](../Common/PTX/RaceSpecification.lean)显式定义 ByteUnionCause(x,y) := ∃byte, cause(byte,x,y)，再以虚拟冲突、该投影中双向均无因果边及非 morally strong 定义 OperationRaceSpecification。它是比较谓词，未替换实际字节 cause，也不声称该投影已经等于 ISA 的完整操作因果关系。

在比较端点形状合法、字节已映射时，OperationRaceSpecification 蕴含当前 dataRace。因此当前 noMixedSizeRace 蕴含按上述操作投影写出的 no-mixed 条件；按该投影定义的两类 taint 也蕴含当前 tainted。逆向 race 等价额外需要：任一字节上的因果边能传递到该操作对的每个冲突字节。模型没有假定这个性质，更没有把它加到 Kernel Pre。

[RaceProjection](../Tests/MemoryModel/RaceProjection.lean)展示为什么不能省略该义务：两个形状合法、完整重叠且已映射的操作，在字节0有显式因果边、字节1没有；当前字节模型仍在字节1检测到 race，但按 ByteUnionCause 投影后操作对已排序。这个关系级边界显式提供 cause，不是实际集成 cause、完整候选或硬件反例。它证明无条件的投影等价不成立，尚未证明实际解释器与协议会生成该情形。

这些单向包含也不等于整组内存公理的行为包含证明。CoherenceRaceFreedom 同样依赖具体字节 race，必须连同 co、rf、实际 cause 及适用保护共同审核，不能仅由 taint 或 no-mixed 的单向比较宣称整模型可靠。

## 未完成边界

本批认证的是 conflict 的表示及普通标量事件接入，不是完整 race、taint 或 cause 对应。最终字节 cause 还依赖地址/proxy 路径及完成规则；不能把上述存在某个冲突字节的等价直接提升为字节 race、全局 mixed-size guard 或 taint 的等价。也未修改论文的 mixed-size 适用保护、NTA/Fence-SC 省略或已验证的异步语义。

当前 10 个原规约 Kernel 与实际 MoE 组合的来源闭包未改变；新证明模块通过当前源码检查后由项目 Audit 审计。验证范围以 [validation.json](../validation.json) 和 [verification.json](../References/verification.json) 为准。
