# Kernel 目录与证明入口

每个独立 Kernel 的 PTX、Lean 程序、原始规约和全部专用证明放在自己的目录。读者默认已了解论文；各目录 README 直接解释实际计算与证明推导，不重复 GPU 入门知识。当前集合包含10个独立 Kernel，MoEPipeline 是实际三阶段组合，不计作第11个 Kernel。


## 文件与目录导读

| 文件或目录 | 内容与用途 |
| --- | --- |
| [各 Kernel 目录](#当前集合) | 下面的表逐一说明实际计算和最终检查入口；每个目录 README 进一步解释本目录文件。 |
| [MoEPipeline/](MoEPipeline/README.md) | 路由、专家与合并三个实际 Kernel 的契约组合和阶段内存交接。 |

先读 TwoThreadAdd 看最短证明闭环；再按矩阵/同步机制选择 AmpereTiledMatmul 或 HopperMatmulParam。通用文件结构见下文。


## 当前集合

| 目录 | 实际计算 | 最终检查入口 |
| --- | --- | --- |
| [AmpereTiledMatmul](AmpereTiledMatmul/README.md) | cp.async / ldmatrix / mma.sync 分块矩阵乘 | [Proof.lean](AmpereTiledMatmul/Proof.lean) |
| [Elementwise](Elementwise/README.md) | 逐元素仿射映射 | [Certificate.lean](Elementwise/Certificate.lean) |
| [FlashAttention](FlashAttention/README.md) | 点积、在线 softmax 与 attention 输出 | [Certificate.lean](FlashAttention/Certificate.lean) |
| [HopperMatmulParam](HopperMatmulParam/README.md) | 按值描述符、双缓冲 TMA / mbarrier / WGMMA 矩阵乘 | [Proof.lean](HopperMatmulParam/Proof.lean) |
| [MoECombine](MoECombine/README.md) | 两个专家输出逐元素合并 | [Certificate.lean](MoECombine/Certificate.lean) |
| [MoEExperts](MoEExperts/README.md) | 所选专家内积与未选专家零输出 | [Certificate.lean](MoEExperts/Certificate.lean) |
| [MoERouting](MoERouting/README.md) | 两个分数的 top-1 路由 | [Certificate.lean](MoERouting/Certificate.lean) |
| [ScalarMatmul](ScalarMatmul/README.md) | 标量循环矩阵乘 | [Proof.lean](ScalarMatmul/Proof.lean) / [CorrectnessProof.lean](ScalarMatmul/CorrectnessProof.lean) / [NonvacuityProof.lean](ScalarMatmul/NonvacuityProof.lean) |
| [SimpleMegakernel](SimpleMegakernel/README.md) | 原子 ticket 分配与动态分支 | [Proof.lean](SimpleMegakernel/Proof.lean) |
| [TwoThreadAdd](TwoThreadAdd/README.md) | 两个线程的32位模加法 | [Proof.lean](TwoThreadAdd/Proof.lean) |

[MoEPipeline](MoEPipeline/README.md)组合实际 MoERouting、MoEExperts、MoECombine；[基准清单](../Benchmarks/manifest.json)引用这些真实文件，没有复制程序或伪造性能数据。

## 单个 Kernel 的一般结构

```text
Kernels/<name>/
├── README.md                 计算、规格与实际证明过程，采用11节规范
├── kernel.ptx                实际被证明的 PTX
├── Ptx.lean                  parser/exporter 生成的源 AST 和字节哈希
├── Kernel.lean               Program、launch、布局、原始 Pre/Post
├── Proof.lean                统一证明入口
├── ...Proof.lean             同一 Kernel 的专用证明分解
├── Certificate.lean          如有，集中导出最终结论及公理依赖
├── export_kernel.py 等       如有，仅本 Kernel 的源码适配工具
└── NativeABI/ 等             如有，本 Kernel 专属的入口元数据和必要参考
```

复杂证明可以在本目录拆成多个文件；不会把一个 Kernel 的 PTX、规格和证明分散到仓库的不同目录。专用的参数、固定尺寸、PC、线程布局和 frame 引理均留在这里。`Common/Proof` 只接收 Kernel 无关的共享推导。

MoEPipeline 是例外的组合目录：它复用三个阶段各自的实际 PTX，不生成虚假的 `kernel.ptx` 或第四个执行器。MoE 族共享的 arena 观察引理归组合目录所有，结构检查只允许三个阶段显式引用 `MoEPipeline.ArenaObservationProof` 这条族内共享边界。

## 证明和证据

```text
原 PTX 与公共 Program 对应
  → 任意完整候选的实际轨迹与事件
  → 同一 Consistent 见证中的关系约束
  → Oracle 性质、控制流与计算
  → 输出写入及 Observer
  → 对所有合法完整执行成立的 Post
```

另构造同一候选同时满足 Consistent 和 Complete 的逐 Pre 见证，并独立证明 Pre 有实例。三项义务不能相互替代，也不声称所有执行必然终止。

每个 README 的第10节链接当前证书；证书绑定当前传递源码闭包。模块迁移后必须重新检查，不能只修改哈希沿用旧的通过结论。完整论文范围、原作者源码身份及硬件包含关系的限制见 [STATUS](../Docs/STATUS.md)与[证明流程](../Docs/PROOF_WORKFLOW.md)。

MoERouting 的 [NativeInputProof / NativeMemoryProof / NativeCertificate](MoERouting/README.md) 分别负责实际 host 字节、设备分数数组到原 Pre、三项最终结论。它们仍与本 Kernel 的 PTX、AST 和原证明放在同一目录，不另建解释器或 Kernel 变体。

AmpereTiledMatmul 的 [原生入口证明](AmpereTiledMatmul/README.md) 在同一目录分为实际host参数、行/列主序矩阵字节、设备初始化到原Pre、最终证书四步。包含K=0，不复制PTX或另设解释器。

任意兼容分配扩展的完整证书入口为各目录的 `NativeAllocationCertificate.lean`；当前覆盖 TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、AmpereTiledMatmul、MoERouting、MoECombine。它们从真实有限表生成完整 Observer 域，并保留原 Pre 下的全称 Post、同候选全部22项/Complete 及独立 Pre 实例；其余三个及通用驱动分配/生命周期仍待接入。
