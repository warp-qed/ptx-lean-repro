# PTXLean 复现

独立复现《Formalizing PTX in Lean to Prove GPU Kernel Correctness》v1。所有 Kernel 使用同一公共 PTX 执行、内存及一致性模型。完整论文模型的覆盖与语义审核仍未完成。

所有 Lean 构建、证明检查和公理审计仅在 SSH hina 的本项目隔离环境运行。工具链、依赖和参考版本分别固定在 toolchain.lock.json 与 References/sources.lock.json。

本轮共有 10 个 Kernel 具备全称正确性、逐原始 Pre 的联合非空洞性及 Pre 可满足性证书：TwoThreadAdd、SimpleMegakernel、ScalarMatmul、Elementwise、AmpereTiledMatmul、HopperMatmulParam、FlashAttention、MoERouting、MoEExperts、MoECombine。实际 MoE 三阶段顺序组合另有证书，不重复计数。这些独立变体覆盖论文所述 7 类应用、9 个 entry 的计算职责，另加 TwoThreadAdd；作者源码身份和完整验证范围的一致性尚未认证。

HopperMatmulParam 保留双缓冲 TMA/mbarrier/WGMMA 流水线，使用两个按值入口描述符，共 68 条 PTX。其完整公共 Consistent、Complete 和矩阵 Post 已连接到同一实际执行；它不是作者尚未公开的 98 条源码。旧 HopperMatmul 的全局描述符反例保留为独立诊断，不计入已迁移 Kernel。

所有 Kernel 共用固定入口输入规则：ld.param、按值描述符及实际 generic/global 参数别名直接读取本次启动的固定字节；缺失、编码不合法或不支持的跨来源访问明确失败。普通 global/shared 数据读取仍使用 Oracle，并受原公共内存公理约束。见 [固定输入规则](References/reviews/fixed-entry-input.md)。

- [Kernel 目录及一般结构](Kernels/README.md)
- [Hopper 计算与完整证明过程](Kernels/HopperMatmulParam/README.md)
- [公共模型](Common/PTX.lean)
- [实际覆盖与迁移状态](model-status.json)
- [论文对应](PAPER_MAPPING.md)与[固定 ISA 对应](ISA_MAPPING.md)
- [检查结果](validation.json)

本轮检查保留所有已验证异步组件和测试，只重编译源码或传递依赖变化的模块；复用结果须有成功编译收据及完整传递源码哈希。全项目公理审计检查所有当前项目定理。构建成功不等于模型已经忠实覆盖全部论文或真实硬件行为。

统一复现入口为 `bash scripts/check_all.sh`；其完整证明检查使用空项目缓存与固定外部依赖，并检查所有当前模块和定理的公理依赖。

存储声明、完整范围与所有者检查、显式模块装载初始化及真实PTX文本链路见[实现复核](References/reviews/source-storage-and-module-initialization.md)和[针对性整合记录](References/source-storage-targeted-integration-check.json)。本批10个Kernel原Pre下的完整证书与实际MoE组合已重验，未重跑未改动的完整异步测试集合；全项目审计历史记录保留为2144，不标成本批重新执行。SC生成边与普通base关系的表示证明见[复核](References/reviews/fence-sc-generator-order.md)。完整论文/ISA/原生ABI及作者源码身份仍未认证。
