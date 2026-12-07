# 统一接入与覆盖边界

当前接入以[论文映射](../../PAPER_MAPPING.md)、[ISA映射](../../ISA_MAPPING.md)及[当前公共模型审查](current-model-integration-20261204.md)为准。

固定参数入口已替代参数 Oracle；原22项同图一致性约束、noMixedSizeRace 保护和 taint 例外保留。9个 Kernel 的新语义证书与实际 MoE 三阶段组合已通过，Hopper 仍未闭环。全项目回归与完整论文/ISA对应尚未完成。

准入检查整个程序，未支持的指令形式、参数或协议明确拒绝。TMA 当前为 incoming 非交错 tiled 2D；顺序组合明确拒绝跨 launch TMA/tensormap 协议。不能将后台构造器、编译通过或若干应用证明等同于完整语义覆盖。

后续范围更新：固定入口描述符已有独立的全称顺序协议及Hopper实际来源证明，见[协议复核](sequential-entry-tensormap-protocol.md)。本文原时点的TMA全拒绝记录不代表最新接口；可变global缓存历史仍未接入。

后续范围更新：固定入口描述符已有独立的全称顺序协议及Hopper实际来源证明，见[协议复核](sequential-entry-tensormap-protocol.md)。本文原时点的TMA全拒绝记录不代表最新接口；可变global缓存历史仍未接入。
