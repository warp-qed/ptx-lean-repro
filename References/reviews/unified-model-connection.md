# 公共模型的统一接入审查

当前150模块和准入状态的完整审查见[2026-12-04接入审查](current-model-integration-20261204.md)。本页保留前几批接入的来源和回归记录；Hopper最新实际TMA写入/自身完成端点已公开，phase与消费者对应仍未闭合。

本文区分三件事：指令可以通过准入；实际事件受同一22项约束检查；某个具体Kernel已经完成全称Post及逐Pre非空洞性。前两者不自动推出第三者。所有“接入”结论仅覆盖显式支持的形式，完整论文/ISA语义对应仍未认证。

| 机制 | 统一入口状态 | 保留的必要条件 / 未完成项 |
| --- | --- | --- |
| 标量、普通读写、原子、完整CTA barrier、shuffle | 已接入既有统一模型 | 支持类型、宽度、限定符和实际匹配约束；named-count/arrive/reduction barrier仍拒绝 |
| MMA / ldmatrix / WGMMA | 已接入所表示的dense half/BF16形式 | 原始矩阵记录、参与者匹配、寄存器与内存同步条件保持；不能据此宣称支持其他dtype/K形状 |
| 显式mbarrier / incoming tiled2D TMA | 已接入 | 原有生命周期、完成身份、计数、非传递proxy规则不变；其他TMA维度/模式没有静默降级 |
| 线性bulk / copy-mbarrier / bulk group | 新接入，专项及冻结全量回归通过 | 四条无tensor/multicast/mask/report的路线；作用域、完成方式、cache组合检查；既有全部组件保留 |
| generic→tensormap release/acquire proxy fence | 已表示形式接入统一入口 | 实际global128B acquire范围、scope、方向与配对条件保留；不新增Observer或执行见证 |
| 受限/fabric proxy、单方向普通fence、named barrier | 统一准入仍拒绝 | 未实现必要协议不会静默通过；局部定义不算端到端支持 |
| 多Kernel顺序组合 | 已接入，实际三Kernel MoE组合已有证书 | API同步后的实际global字节交接；跨launch tensormap更新仍在限制范围外 |

## 模块与证明如何复用

Common/PTX/AdmissionCompatibility.lean保留早期准入和9a9578b bulk集成准入两份独立定义，证明两批旧可准入指令仍可准入；旧ComponentConsistent证书可以保留相同图、关系和匹配见证。新增准入没有删减原22项条件。BulkUnifiedFrameRules只补实际解释器的控制状态和事件前缀性质，没有增加执行、Observer或存在性回调。

原有bulk与copy-mbarrier局部fixture继续保留：placeholder rf/co的图仍只算组件证据。不会因为指令准入开放，就把它们改报为全套Consistent见证。OrdinaryCopyIntegration中已有完整组件证书仍复用；原来暂时断言bulk组拒绝的测试改为开放断言，同时保留copy/WGMMA .read拒绝检查。

## Kernel闭环状态

TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention、MoERouting、MoEExperts、MoECombine共8项维持已发布统一模型下的全称正确性、逐Pre同图非空洞性及Pre可满足性。实际三阶段MoEPipeline单列，不能当作第9个Kernel。本批统一准入扩展已通过同一冻结源码快照的全量回归；迁移数量仍为8，Hopper不计入。

Hopper仍为工作中的独立68指令源码重建；论文报告98条，未获取作者源码，不能宣称源码身份相同。已经证明完整实际轨迹、全部实际图WGMMA寄存器安全、真实描述符/入口累加值/地址对应，以及保留明确内存前提的实际点积更新。成功acquire wait已接到实际已完成主阶段，但该阶段与tile/TMA写入的匹配、原始矩阵Post及逐Pre非空洞性尚未完成，不计入迁移数。

## 实际端到端阻碍

参数读取正确性与全局noMixed条件的依赖仍未解决。已有原始Pre下的Ampere重建模型反例；这不是作者实现、论文或硬件错误的证明。论文G包含launch参数，但未公开ld.param具体实现。固定版本TxVerify将参数加载作本地launch输入读取，这仅提供独立实现参考，不能直接证明对当前整数地址/物理别名模型的收紧正确。

仍需按实际依赖完成Hopper输入来源、阶段重用、整轮数学归纳和Observer输出，并构造同一22项约束下的执行见证。论文明确省略的NTA与Fence-SC公理另列为论文范围，而不能与尚未实现的必要机制混为一谈。

参考：论文v1 https://arxiv.org/html/2611.04447v1 ；PTX9.4 https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html ；固定TxVerify参数参考 https://github.com/mlc-ai/tx-verify/blob/399dad554150824bb6e3784d8479808ff0c10e7b/Lemmas/Flow/ParamObject.lean

冻结回归完成时间：2026-12-04T00:35:15.562002+00:00。源码跨语言检查完成时间：2026-12-04T00:46:32.452508+00:00。全部现有语义后端及旧Kernel规约保持原哈希；改变的现有源码只有Admission、RunEventRules、准入测试与Kernel索引。详细记录见validation.json。

本次方向性接入仅增加严格源码形式、准入与实际控制/事件保持证明。ProxyFenceUnifiedFrameRules从实际求值提取记录，并证明其满足原supportedFor；没有改变ProxyOrdering、内存保护、ComponentConsistency或任何Kernel源/规约。旧已发布检查时间保留为历史记录；本批完整结果以validation.json为准。

方向性接入全新缓存回归完成于 2026-12-04T02:22:03.519337+00:00；源码跨语言检查完成于 2026-12-04T02:33:33.488302+00:00。全部旧Kernel源/规约、ComponentConsistency与语义后端原哈希保持。
