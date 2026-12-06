# PTXLean 复现

独立复现 Formalizing PTX in Lean to Prove GPU Kernel Correctness v1。目标是完整通用 PTX 模型及论文应用的证明；当前尚未完成完整模型及其语义复核。

所有 Lean 检查仅在 SSH hina 的本项目隔离环境运行，不在本机安装 Lean。固定工具链、依赖与参考版本见 toolchain.lock.json 和 References/sources.lock.json。

所有 Kernel 共用同一入口输入规则：ld.param、按值描述符及实际 generic/global 参数别名直接读取本次启动的固定字节，不消费 Oracle 查询。保留实际事件、地址与字节载荷；缺失、编码不合法或不支持的跨来源访问明确失败。普通 global/shared 数据读取仍使用 Oracle，并受公共内存公理约束。方法及边界见 [统一固定输入读取](References/reviews/fixed-entry-input.md)。

本轮统一读取规则已通过完整模块回归和公理审计。验证从空项目缓存开始，后续只复用源码及全部传递依赖一致、且编译成功的结果；旧项目缓存不会作为导入回退。记录见 [本轮审计](References/fixed-input-cold-audit.json)。

当前直接参数模型下，AmpereTiledMatmul、TwoThreadAdd、SimpleMegakernel、ScalarMatmul、Elementwise、FlashAttention、MoERouting、MoECombine、MoEExperts 共 9 个 Kernel 的全称正确性、逐原始 Pre 的联合非空洞性及 Pre 可满足性已检查。证明仅依赖 Lean 标准逻辑公理。具体源码哈希与结论记录在 References/*-direct-parameter-check.json。

TwoThreadAdd 和 SimpleMegakernel 仅保留公共模型实现，入口为各自的 Kernel.lean 和 Proof.lean。旧局部解释器与对应的片段导出器已移除。

实际 MoE 三阶段顺序组合已通过本轮检查，见 References/moepipeline-direct-parameter-check.json。新的 HopperMatmulParam 已证明原 Pre 下任意完成执行的完整轨迹分解，以及实际入口与固定描述符输入绑定；矩阵 Post 和联合非空洞性仍未完成。旧 HopperMatmul 的全局描述符版本保留为已验证反例诊断；其执行存在性证明不能移用于新 ABI 版本。已验证异步组件和测试均保留。

- [各 Kernel 与目录结构](Kernels/README.md)
- [公共模型](Common/PTX.lean)
- [覆盖与迁移状态](model-status.json)
- [检查记录](validation.json)

完整检查入口为 bash scripts/check.sh。完整证明检查从空项目缓存重编译项目内全部传递依赖，只复用固定的外部Lean库；项目旧编译产物不会作为导入回退，并对全部当前模块执行公理审计；源码哈希和范围见 validation.json 及 References 中的检查记录。

已通过的9个 entry 包含额外的 TwoThreadAdd；对应论文8/9个 entry、6/7类应用，Hopper 仍未闭环。

Hopper描述符版本新增已检查闭环：从实际完整源程序和原数值Pre推出全局noMixedSizeRace，并启用同一候选的内存公理；预取及每次实际回填均已连接到矩阵数据，所需不变量由同一次实际源程序运行恢复；WGMMA寄存器安全与全部实际成功等待的phase编号也已证明。每次copy自身complete-tx的phase归属仍是关键未完成依赖。WGMMA共享读取未污染性、最终矩阵Post和逐Pre联合非空洞性仍未完成，已迁移Kernel数量仍为9。详见 Kernels/HopperMatmulParam/README.md。
