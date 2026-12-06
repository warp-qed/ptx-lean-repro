# PTXLean 复现

独立复现 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1。目标是完整通用 PTX 模型及论文应用的证明；当前尚未完成完整模型及其语义复核。

所有 Lean 检查仅在 SSH hina 的本项目隔离环境运行，不在本机安装 Lean。固定工具链、依赖与参考版本见 toolchain.lock.json 和 References/sources.lock.json。

入口 ld.param 从本次启动的固定参数字节直接解码，保留实际读取事件，不消费 Oracle 查询；缺失或编码不合法即失败，不提供旧模式或回退。普通全局内存读取仍使用 Oracle，并受公共内存公理约束。

当前直接参数模型下，AmpereTiledMatmul、TwoThreadAdd、SimpleMegakernel、ScalarMatmul、Elementwise、FlashAttention、MoERouting、MoECombine、MoEExperts 共 9 个 Kernel 的全称正确性、逐原始 Pre 的联合非空洞性及 Pre 可满足性已检查。证明仅依赖 Lean 标准逻辑公理。具体源码哈希与结论记录在 References/*-direct-parameter-check.json。

TwoThreadAdd 和 SimpleMegakernel 仅保留公共模型实现，入口为各自的 Kernel.lean 和 Proof.lean。旧局部解释器与对应的片段导出器已移除。

实际 MoE 三阶段顺序组合已通过本轮检查，见 References/moepipeline-direct-parameter-check.json。Hopper 已构造原始 Pre 下任意 T 的完整实际执行，包括输出和 ret；已证明候选 Complete 且 FaultFree，尚未证明同一候选的 Consistent、矩阵 Post 或联合非空洞性。已验证异步组件保留；完整回归通过前，不将专项检查描述为整个项目已完成。

Hopper 的已有 T=2 诊断候选现已在同一具体见证上检查程序点唯一性、异步标识、SC 结构、完整 CTA barrier 和 MBarrierProtocol，并构造两个真实 mbarrier 对象的完整历史。同一历史与完整原始 base causality 的兼容性也已验证，完整 BulkCompletionProtocol 也已验证，形成同一见证的七项原始因果证据。完整 WGMMA 及其他接受字段仍待验证，尚无完整 Consistent 或矩阵 Post；见 [共同七项证据检查记录](References/hopper-bulk-completion-witness-check.json)。

同一见证的原 WgmmaGroupRules 也已完整验证，包括128个实际参与者、真实输入读与异步 issue 的绑定；collective control 和受同步条件保护的结果规则仍待完成，故完整 WGMMA 协议与 Consistent 尚未得到证明。见 [WGMMA 组与输入检查记录](References/hopper-wgmma-group-witness-check.json)。


- [各 Kernel 与目录结构](Kernels/README.md)
- [公共模型](Common/PTX.lean)
- [覆盖与迁移状态](model-status.json)
- [检查记录](validation.json)

完整检查入口为 bash scripts/check.sh。检查采用精确源码及依赖复用，并对全部当前模块执行公理审计；源码哈希和范围见 validation.json 及 References 中的检查记录。

已通过的9个 entry 包含额外的 TwoThreadAdd；对应论文8/9个 entry、6/7类应用，Hopper 仍未闭环。
