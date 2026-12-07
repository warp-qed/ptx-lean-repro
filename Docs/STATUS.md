# 已完成与未完成

本页描述当前有效实现。应用证明闭环、模型语义覆盖及作者源码身份是不同结论；完整模型完成标志仍为 false。

## 已完成

| 项目 | 当前结果 |
| --- | --- |
| 统一执行主线 | 统一 Program/Oracle/State/step/run、字节事件、Consistent/Complete/observe 已用于当前所有 Kernel。 |
| 基础与应用证明 | 10 个独立 Kernel 均有原 Pre 下全称正确性、逐 Pre 联合非空洞性及独立 Pre 实例；MoE 实际三阶段另有证书。 |
| GPU 机制连接 | 已表示 barrier/shuffle/proxy/async copy/mbarrier/TMA/ldmatrix/MMA/WGMMA 形式接入同一图与协议。 |
| 入口与源码 | 固定入口字节直接读取；当前 PTX/AST、统一解码与启动配置有专项证明。 |
| 可信检查 | 已有语义/回归测试、公理审计和源哈希证据；本次收尾的完整检查状态由 validation.json 给出。 |

正式 Kernel：AmpereTiledMatmul、Elementwise、FlashAttention、HopperMatmulParam、MoECombine、MoEExperts、MoERouting、ScalarMatmul、SimpleMegakernel、TwoThreadAdd。MoEPipeline 是实际三阶段组合，不计为第 11 个 Kernel。覆盖论文 7 类计算职责，不声称源码同一。

## 未完成及下一阶段顺序

| 优先级 | 工作 |
| --- | --- |
| P1 | 逐定义核对内存关系、公理适用条件、proxy 与异步访问粒度，形成可核查的语义对应结论。 |
| P2 | 核对论文实际需要的指令形式/限定符/目标限制及应用范围，补齐真实缺失；不以作者源码不可得为完成依据。 |
| P3 | 完善必要前端/表达式/声明与 ABI 对应，包括 constant-buffer 地址转换限制与机器相关 16 位计算。 |
| P4 | 按实际依赖扩展 tensor-map 原生编码及可变 global 描述符跨启动缓存历史；保持固定入口协议。 |
| P5 | 后续基准与证明自动化：先稳定公共接口，再记录真实证明成本、反馈和泛化结果。 |

## 终极要求验收对照

| §17 项 | 结论 | 证据与边界 |
| --- | --- | --- |
| 1–5 统一执行、Oracle、字节图、Consistent、Complete/Observer | 当前支持范围已接入 | Common/PTX 与全部当前 Kernel；完整语义覆盖仍未认证 |
| 6 论文及 NVIDIA 语义审核 | 部分完成 | PAPER_MAPPING、ISA_MAPPING、SEMANTIC_AUDIT；逐定义可靠性仍待完成 |
| 7 独立语义及回归测试 | 已有 | Tests；局部 fixture 不等于完整候选见证 |
| 8 多类 Kernel 共用模型 | 已完成当前集合 | 10 个独立 Kernel、实际 MoE 组合 |
| 9–10 全称正确性与非空洞性 | 已完成当前集合 | 各 Kernel 证书另含 Pre 可满足性 |
| 11 无占位/自定义公理绕过 | 由当前检查证据判定 | 前端源扫描与全部项目定理公理审计 |
| 12 统一脚本复现 | 入口已实现；当前运行范围见验证结果 | scripts/check_all.sh 与 validation.json；不能仅凭脚本存在判为完成 |
| 13 范围/抽象/假设 | 已明确记录 | LIMITATIONS、TRUSTED_COMPUTING_BASE |
| 14 模型、引理、Kernel、自动化解耦 | 当前依赖检查；自动化未完成 | 公共层不引用 Kernel；自动化按需求后续扩展 |

## 收尾边界

GitHub 当前树只保留有效源码、当前说明、固定来源和必要证据。阶段流水账、替代模型和过期状态不作为发布内容。当前代码的收尾不把尚未完成的完整论文模型目标改判为完成。

语义测试已保留并建立四类代表性清单，但全部规范行为的覆盖矩阵尚未审核完成；不得把组件测试当作完整合法执行或硬件覆盖证明。


当前公共内存审核已验证 SC 生成边闭包在实际集成 base 层的表示等价性，以及完整严格 SC 偏序的见证范围对应。[Store Buffering](../Tests/Execution/StoreBuffering/README.md) 已从实际 PTX 源码启动，证明同一候选满足统一 Consistent、Complete、noMixedSizeRace 和两次读取为 0；同一图的跨位置 po/communication 环与 SC-per-location 同时成立。该符合性测试不计为新 Kernel。当前检查范围以 validation.json 为准，完整模型及逐定义语义对应仍未认证。


当前 ldmatrix 目标规则已区分 sm_75 的全 lane 地址义务与 sm_80+ 的行供应者义务，并接入完整源码模块到实际解释器。已有 Ampere 源码目标及原 Pre/Post 不变；其证明复核及本批检查范围见 validation.json。其他公共语义、16 位机器计算、原生 ABI/描述符及可变 tensor-map 跨启动历史仍未全部完成。


双向 proxy/alias 的九类路径表示已与当前 genericProxyLeg 分解建立双向数学等价，并使用真实集成 base；这完成路径分解这一项审核。实际 async fence 的双向方向、CTA 与状态空间 guard 已有实际执行对应；方向性 tensormap fence、隐式完成分支及完整硬件对应仍待完成。


当前已支持普通向量 load/store 的实际分量事件、地址解析、声明尺寸（至多 8 字节）和排列已有通用来源证明；实际 async fence 的方向/CTA/状态空间 guard 也已绑定成功解释器执行。方向性 tensormap fence、隐式完成及其余访问分解仍需审核。未新增 Kernel、修改原规约或削弱现有异步语义。


论文读值条款与当前来源/值两个约束的双向表达对应已接到同一统一候选及实际 cause；全局 mixed-size guard 与局部 taint 保护保留，关系级适用边界已有独立检查。该结论不认证完整 race/cause 语义；方向性 proxy、其余访问分解、必要指令/ABI/描述符与缓存历史仍未完成。固定 ISA 的额外混合大小原子保证与论文保护策略的差异见 ISA_MAPPING。
