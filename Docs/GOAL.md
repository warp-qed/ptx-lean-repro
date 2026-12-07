# 当前 Goal 与执行顺序

应用 goal 状态为 active。完整目标是独立实现论文 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1 的全部建模范围，并满足 REQUIREMENTS.md；不以当前 Kernel 证书集合代替完整模型完成。

## 当前阶段：公共语义对应

文件整理、当前实现说明及源码同步已完成，继续推进公共内存/proxy 和必要指令/ABI 对应。当前10个 Kernel 的原 Pre 下全称正确性、逐 Pre 联合非空洞性及 Pre 可满足性，以及实际 MoE 组合，必须保持。

当前已验证 SC 生成边在实际集成 base-causality 中的闭包表示等价性，以及任意外部严格 SC 偏序与准入生成见证闭包的双向范围对应。实际源码 Store Buffering 已接入统一解释器和完整 Consistent/Complete：同一候选无混合大小竞态、两次读取为 0，并有跨位置 po/communication 环。它是独立语义符合性测试，不增加论文应用 Kernel 数量。

## 接下来的工作

1. 在已验证的实际弱内存完整候选基础上，继续逐定义核对内存公理适用条件、proxy 路径及访问分解。
2. 补齐论文实际需要的指令形式、限定符和目标条件，明确其余支持边界。
3. 推进原生 ABI/描述符及可变 tensor-map 跨启动缓存历史的实际缺口。
4. 公共引理按具体证明需求补充；证明自动化与成本测量在公共模型可靠后推进。

完整模型、完整规范对应和作者源码范围对应仍未完成。检查范围与未完成项以 STATUS.md、NEXT_PHASE.md 和 validation.json 为准。

每120分钟汇报实际进度；Lean仅在hina的隔离项目运行，合计最多20CPU、200GiB，每模块1800秒。相关修改合批，默认针对性检查，重要整合时再扩大范围。


当前 ldmatrix 目标规则已区分 sm_75 的全 lane 地址义务与 sm_80+ 的行供应者义务，并接入完整源码模块到实际解释器。已有 Ampere 源码目标及原 Pre/Post 不变；其证明复核及本批检查范围见 validation.json。其他公共语义、16 位机器计算、原生 ABI/描述符及可变 tensor-map 跨启动历史仍未全部完成。


双向 proxy/alias 的九类路径表示已与当前 genericProxyLeg 分解建立双向数学等价，并使用真实集成 base；这完成路径分解这一项审核。实际 async fence 的双向方向、CTA 与状态空间 guard 已有成功解释器执行对应；已支持普通向量 load/store 的实际分量地址、声明宽度及排列也有通用来源证明。方向性 tensormap fence、隐式完成及其余访问分解与完整硬件对应仍待完成。


论文读值条款与当前来源/值两个约束的双向表达对应已接到同一统一候选及实际 cause；全局 mixed-size guard 与局部 taint 保护保留，关系级适用边界已有独立检查。该结论不认证完整 race/cause 语义；方向性 proxy、其余访问分解、必要指令/ABI/描述符与缓存历史仍未完成。固定 ISA 的额外混合大小原子保证与论文保护策略的差异见 ISA_MAPPING。
