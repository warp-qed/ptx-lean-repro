# Shuffle：源 lane 与谓词的规范核对

本页核对固定 [PTX ISA9.4 §9.7.10.6 shfl.sync](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-shfl-sync) 的源 lane 计算。源码和当前检查范围以 [validation.json](../validation.json) 为准。这是已表示 shuffle 算法的对应，不是完整 warp 调度、UB-freedom 或硬件认证。

## 文件和接入

| 文件 | 作用 |
| --- | --- |
| [ShuffleTypes](../Common/PTX/Syntax/ShuffleTypes.lean) | 原控制字、四种模式、shufflePartner、成员掩码及允许的32位字值。 |
| [Shuffle](../Common/PTX/Semantics/Shuffle.lean) | 原evalShuffle消费任意合类型Oracle答案、产生实际shuffle事件并写寄存器；同文件的ShuffleRules负责跨lane匹配和值约束。 |
| [ShuffleSpecification](../Common/Proof/Correspondence/ShuffleSpecification.lean) | 按规范另写不限宽整数候选lane与谓词，证明原有限lane检查等价，并连接实际谓词写入及同一CandidateConstraints见证。 |
| [ShuffleProtocolSpecification](../Common/Proof/Correspondence/ShuffleProtocolSpecification.lean) | 直接实际事件、mask/warp、退出豁免、完整匹配字段和独立 ISA 源 lane 的表达。 |
| [ShuffleProtocolCorrespondence](../Common/Proof/Correspondence/ShuffleProtocolCorrespondence.lean) | 双向核对所有原匹配字段，并连接 single/stream 同一个 CandidateConstraints 见证。 |
| [ShuffleRendezvousRules](../Common/Proof/Correspondence/ShuffleRendezvousRules.lean) | 从成员就绪、限定符一致及唯一性构造真实 peer，证明它与退出豁免互斥，并连接所选源 lane 的实际输入。 |
| [shuffle-protocol-check.json](../References/shuffle-protocol-check.json) | 上述协议比较、源码闭包与量化/认证边界的检查记录。 |
| [Audit](../Audit.lean) | 将以上派生证明纳入当前项目源码及公理检查。 |

## 比较的算法

规范取b[4:0]作为偏移，c[4:0]为clamp，c[12:8]为segment mask；计算minLane与maxLane后，由up/down/bfly/idx分别得到整数候选j与谓词pval。up按固定规范比较j≥maxLane，其余模式比较j≤maxLane；谓词为假时改选本lane。不要用其他shuffle API的直觉替换这里的固定PTX公式。

原shufflePartner为构造Fin32还检查0≤j<32。`predicate_implies_lane_bounds`证明四种模式的规范谓词为真时，这个范围已经成立；`partner_correspondence`据此同时比较源lane与谓词，覆盖任意32位控制字、所有lane、上溢/下溢及非标准clamp组合。没有预先限制为完整mask、零segment或固定偏移，也不枚举几个常数代替全称证明。

`eval_shuffle_predicate`从真实成功evalShuffle及其实际合类型操作数/Oracle读取，证明可选谓词寄存器得到规范谓词且query恰增加1。Oracle数据答案保持任意，未假设它等于其他lane的值。`protocol_selected_value`只在真实同warp、同generation且所选来源属于成员掩码时使用原值规则；`CandidateConstraints.shuffle_source_value`将其接到原统一单启动候选的同一见证。

## 保持的边界

shfl.sync不因此增加内存SW或proxy顺序。非成员或不活动来源没有无条件正确通信结论；成员匹配、退出豁免及代际协议沿用原公共规则，并有下述直接事件表达的双向比较。字段解码、lane/谓词算法及匹配字段的对应不认证目标架构收敛、调度或 UB-freedom。公共执行器、原Kernel PTX/Pre/Post、全部22项约束及异步协议均未修改。


## 匹配协议的实际事件对应

`PaperShuffle.SyncEvent` 直接要求实际 event? 给出对应 program point 和 shuffle record，不把任意 register 值当作跨 lane 输入。Includes 检查原32位 member mask 的实际 bit；SameWarp 检查完整 CTA 身份和 warp。Exempt 要求真实 threadExit，并要求该线程的全部实际 shuffle 都属于严格更早 generation。

`PaperShuffle.FullRules` 独立列明原协议的六个字段：本 lane 成员资格、同代同线程唯一性、po 上的代际增长、同 warp/代际的 mode 与 member mask 一致、已启动成员就绪或退出豁免，以及实际来源的输入/输出相等。offset、clamp 和输入值不要求跨 lane 相同。选值字段使用已独立核对的 PTX 整数候选/predicate 表达；`source_iff` 对任意四模式、lane 和32位控制字连接原 Fin32 来源。

`rules_iff` 双向比较全部六项匹配字段，使用真实事件视图和严格早代退出条件；没有只检查若干固定 lane 或常数 mask。值保证保留原 source 存在、同 warp/代际和 source 属于 mask 的条件；不向退出或非成员来源添加无条件结果。

`CandidateConstraints.paper_shuffle` 和 `Consistent.paper_shuffle` 保留原全部22项、同一个 witness.shuffles generation map 和实际公共图。single 使用本次启动图，stream 使用同一共同图的每启动协议投影，没有为各阶段另选候选。当前源码及公理检查范围见 validation.json。

这是当前已表示 shuffle 匹配模型与直接事件/ISA 选值表达的比较。完整目标架构收敛及调度的 ISA 对应和 UB-freedom 仍未认证；本比较不增加 memory SW，不改变执行、Pre/PTX/Post 或异步协议。

## 从参与条件到真实来源

只知道“若两个事件已经匹配，输出等于来源输入”还不够：需要先证明要求参与的线程确实有对应事件。`FullRules.member_peer` 将现有三项规则串起来：ready 给出成员的同代事件或退出豁免，qualifiers 给出 mode/member mask 一致，uniqueLane 排除同一线程在这一代有第二个事件。结论量化任意真实接收事件和任意已启动、同 warp、在掩码内且未获退出豁免的成员，不预先指定来源事件编号。

`QualifiedPeer` 只是证明侧对这个真实来源的描述：它必须出现在图中，线程和 generation 必须正确，mode/member mask 必须与接收事件相同。它不固定 offset、clamp、输入值或 Oracle 答案。`member_rendezvous` 进一步证明“唯一真实 peer”与“退出豁免且无 peer”互斥。原因是退出豁免要求该线程的全部 shuffle 严格早于当前代；不能仅凭完整执行最终含有 threadExit，就把一个同代参与者当成已退出。

若这个成员的 lane 等于独立 ISA 公式的 `SourceLane`，`selected_member_input` 在已构造的实际 peer 上使用值规则，得到接收事件的 output 等于 peer 的 input。这里不再把 peer 存在或输出正确作为额外前提。对获退出豁免、非成员或未提供真实来源的情况，不推出该值等式。

`CandidateConstraints.shuffle_member_communication` 和 `Consistent.shuffle_member_communication` 将这个推导接入同一个统一见证；单启动使用原图，顺序启动使用原共同图的逐启动协议视图。它们没有增加第23项约束，也没有修改执行器或 Kernel 规约。

## 尚未覆盖的架构收敛条件

固定 PTX 规范对 sm_6x 及以下另外要求掩码内线程在同一条 shfl.sync 上收敛执行，并限制执行时的活动线程。现有 generation、真实事件和退出豁免不构成活动掩码或 SIMT 调度证明；上面的唯一 peer 结论不能填补这一缺口。源前端目前检查 PTX 版本与最小 SM，但没有完整的旧架构收敛准入或语义对应证明。

这项待完成义务不能改写成所有目标都要求相同静态 PC，也不能用收紧 Kernel Pre 或固定 Oracle 绕过。当前验证只证明已表示协议的参与和值关系；完整架构对应仍保持未认证。
