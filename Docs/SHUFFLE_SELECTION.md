# Shuffle：源 lane 与谓词的规范核对

本页核对固定 [PTX ISA9.4 §9.7.10.6 shfl.sync](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-shfl-sync) 的源 lane 计算。源码和当前检查范围以 [validation.json](../validation.json) 为准。这是已表示 shuffle 算法的对应，不是完整 warp 调度、UB-freedom 或硬件认证。

## 文件和接入

| 文件 | 作用 |
| --- | --- |
| [ShuffleTypes](../Common/PTX/Syntax/ShuffleTypes.lean) | 原控制字、四种模式、shufflePartner、成员掩码及允许的32位字值。 |
| [Shuffle](../Common/PTX/Semantics/Shuffle.lean) | 原evalShuffle消费任意合类型Oracle答案、产生实际shuffle事件并写寄存器；同文件的ShuffleRules负责跨lane匹配和值约束。 |
| [ShuffleSpecification](../Common/Proof/Correspondence/ShuffleSpecification.lean) | 按规范另写不限宽整数候选lane与谓词，证明原有限lane检查等价，并连接实际谓词写入及同一CandidateConstraints见证。 |
| [Audit](../Audit.lean) | 将以上派生证明纳入当前项目源码及公理检查。 |

## 比较的算法

规范取b[4:0]作为偏移，c[4:0]为clamp，c[12:8]为segment mask；计算minLane与maxLane后，由up/down/bfly/idx分别得到整数候选j与谓词pval。up按固定规范比较j≥maxLane，其余模式比较j≤maxLane；谓词为假时改选本lane。不要用其他shuffle API的直觉替换这里的固定PTX公式。

原shufflePartner为构造Fin32还检查0≤j<32。`predicate_implies_lane_bounds`证明四种模式的规范谓词为真时，这个范围已经成立；`partner_correspondence`据此同时比较源lane与谓词，覆盖任意32位控制字、所有lane、上溢/下溢及非标准clamp组合。没有预先限制为完整mask、零segment或固定偏移，也不枚举几个常数代替全称证明。

`eval_shuffle_predicate`从真实成功evalShuffle及其实际合类型操作数/Oracle读取，证明可选谓词寄存器得到规范谓词且query恰增加1。Oracle数据答案保持任意，未假设它等于其他lane的值。`protocol_selected_value`只在真实同warp、同generation且所选来源属于成员掩码时使用原值规则；`CandidateConstraints.shuffle_source_value`将其接到原统一单启动候选的同一见证。

## 保持的边界

shfl.sync不因此增加内存SW或proxy顺序。非成员或不活动来源没有无条件正确通信结论；成员匹配、退出豁免及代际协议仍由原公共规则负责。当前证明核对所列字段解码、lane/谓词算法及实际接入，没有独立认证整套匹配协议、目标架构收敛或调度。公共执行器、原Kernel PTX/Pre/Post、全部22项约束及异步协议均未修改。
