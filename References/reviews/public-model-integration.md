# 当前公共模型接入与证明闭环

以[当前审查](current-model-integration-20261204.md)、[模块机器清单](public-model-module-audit.json)及 model-status.json 为入口。公共模型只有一套 Consistent = KernelAdmitted ∧ ComponentConsistent；同一图及见证上的22项 CandidateConstraints 均保留。有 KernelAdmitted 时可复用 ComponentConsistent 的原同图证明。

入口 ld.param 直接读取固定 launch 镜像，不消费 Oracle 查询；普通数据读取保留原 Oracle 和内存公理。9个 Kernel 及实际 MoE 顺序组合已有新语义证书；Hopper矩阵 Post/逐 Pre 见证与完整语义对应未完成。当前全源码回归进行中，最新范围应查验证记录，不能用旧检查点代替。

所有 kernel 特化布局、PTX和证明在各自目录。未支持指令/协议显式拒绝；已实现的异步机制保留。当前源码不并存旧参数读取、局部解释器或 ABI 绑定模式。
