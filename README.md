# PTXLean 复现

独立复现 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1。目标是完整通用 PTX 模型及论文应用的证明；当前尚未完成完整模型及其语义复核。

所有 Lean 检查仅在 SSH hina 的本项目隔离环境运行，不在本机安装 Lean。固定工具链、依赖与参考版本见 toolchain.lock.json 和 References/sources.lock.json。

入口 ld.param 从本次启动的固定参数字节直接解码，保留实际读取事件，不消费 Oracle 查询；缺失或编码不合法即失败，不提供旧模式或回退。普通全局内存读取仍使用 Oracle，并受公共内存公理约束。

当前直接参数模型下，AmpereTiledMatmul、TwoThreadAdd、SimpleMegakernel、ScalarMatmul、Elementwise、FlashAttention、MoERouting、MoECombine、MoEExperts 共 9 个 Kernel 的全称正确性、逐原始 Pre 的联合非空洞性及 Pre 可满足性已检查。证明仅依赖 Lean 标准逻辑公理。具体源码哈希与结论记录在 References/*-direct-parameter-check.json。

TwoThreadAdd 和 SimpleMegakernel 仅保留公共模型实现，入口为各自的 Kernel.lean 和 Proof.lean。旧局部解释器与对应的片段导出器已移除。

实际 MoE 三阶段顺序组合已通过本轮检查，见 References/moepipeline-direct-parameter-check.json。Hopper 已构造原始 Pre 下任意 T 的完整实际执行，包括输出和 ret；已证明候选 Complete 且 FaultFree，尚未证明同一候选的 Consistent、矩阵 Post 或联合非空洞性。已验证异步组件保留；完整回归通过前，不将专项检查描述为整个项目已完成。

Hopper 的已有 T=2 诊断候选已在同一具体见证上检查全部八项原始因果协议，并独立证明全局 noMixed 条件不成立。原内存约束与 WGMMA 结果规则是受该条件保护的命题；此处验证这些命题并不能提供矩阵乘法的数值等式。最终22项接受条件仍缺其他8项，尚无完整 Consistent、有效反例或 Hopper 矩阵 Post。见 [原始协议与 guard 检查记录](References/hopper-original-protocol-witness-check.json)。

WGMMA 的实际参与者、输入/issue 绑定与 collective control 均已验证。结果规则按原同步 guard 检查；当前候选的 guard 已证明不成立，不能把该条件命题当成矩阵数值正确性。完整 Consistent 仍待其余接受字段。


- [各 Kernel 与目录结构](Kernels/README.md)
- [公共模型](Common/PTX.lean)
- [覆盖与迁移状态](model-status.json)
- [检查记录](validation.json)

完整检查入口为 bash scripts/check.sh。检查采用精确源码及依赖复用，并对全部当前模块执行公理审计；源码哈希和范围见 validation.json 及 References 中的检查记录。

已通过的9个 entry 包含额外的 TwoThreadAdd；对应论文8/9个 entry、6/7类应用，Hopper 仍未闭环。
