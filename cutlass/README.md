# CUTLASS 真实 Bug 形式化验证目录

本目录仿照 [Kernels/](../Kernels/README.md) 的目录结构，收录基于公共 PTX-Lean 模型对真实 CUTLASS 同步与内存模型 bug 修复前后的端到端形式化验证案例。所有子目录、模块、定理与文档均以 bug 编号和目标 kernel 命名。

## 文件与目录导读

| 目录 | 目标 Kernel 与 Bug | 最终检查入口 |
| --- | --- | --- |
| [Bug0007CtaReduce](Bug0007CtaReduce/README.md) | `BUG-0007`（`sync`）：`TGV::gqa::cta_reduce`（CUTLASS PR `#3600`）缺失 `bar.sync` 导致的跨归约共享内存竞态 | [Proof.lean](Bug0007CtaReduce/Proof.lean) / [Certificate.lean](Bug0007CtaReduce/Certificate.lean) |
| [Bug0065Umul128](Bug0065Umul128/README.md) | `BUG-0065`（`numeric`）：`cutlass::umul128`（CUTLASS PR `#3520`）跨项低位误加与进位丢失导致的 128 位乘法错误 | [Proof.lean](Bug0065Umul128/Proof.lean) / [Certificate.lean](Bug0065Umul128/Certificate.lean) |
| [Bug0024RmsNormOffset](Bug0024RmsNormOffset/README.md) | `BUG-0024`（`memory_access`）：`blackwell_rmsnorm`（CUTLASS PR `#3926`）多 CTA 32 位偏移乘法溢出回绕导致跨 CTA 内存覆写与漏写 | [Proof.lean](Bug0024RmsNormOffset/Proof.lean) / [Certificate.lean](Bug0024RmsNormOffset/Certificate.lean) |
| [Bug0001CpAsyncScale](Bug0001CpAsyncScale/README.md) | `BUG-0001`（`data_movement`）：`SM90_U32x2_STSM_N` / `cute::copy`（CUTLASS PR `#3816`）无保护 `cp.async` 过宽异步拷贝覆写相邻共享内存槽位 | [Proof.lean](Bug0001CpAsyncScale/Proof.lean) / [Certificate.lean](Bug0001CpAsyncScale/Certificate.lean) |
| [Bug0063BitAndReduce](Bug0063BitAndReduce/README.md) | `BUG-0063`（`computation`）：`cutlass::bit_and` / `TensorReduce`（CUTLASS PR `#3531`）`logical_and` 归约误用布尔归一化代替按位与 | [Proof.lean](Bug0063BitAndReduce/Proof.lean) / [Certificate.lean](Bug0063BitAndReduce/Certificate.lean) |
| [Bug0050SparseSplitK](Bug0050SparseSplitK/README.md) | `BUG-0050`（`data_mapping`）：`sparse_gemm` Split-K（CUTLASS PR `#3625`）遗漏 `/ kElementsPerElementE` 导致元数据 `E` 指针错位与跨 CTA 原子归约错误 | [Proof.lean](Bug0050SparseSplitK/Proof.lean) / [Certificate.lean](Bug0050SparseSplitK/Certificate.lean) |
| [Bug0018PipelineTail](Bug0018PipelineTail/README.md) | `BUG-0018`（`control_flow`）：`sm90_mma_tma_gmma_ss_warpspecialized_fp8_blockwise_scaling`（CUTLASS PR `#2275`）缺失 `k_tile_count == 1` 保护导致消费者尾部读取未写入共享内存槽位 | [Proof.lean](Bug0018PipelineTail/Proof.lean) / [Certificate.lean](Bug0018PipelineTail/Certificate.lean) |

各案例的实测构建耗时、代码规模膨胀比与 PTX-Lean 工程局限性分析见 [TIMING_AND_LIMITATIONS.md](TIMING_AND_LIMITATIONS.md)。

## 单个案例的一般结构

```text
cutlass/<BugName>/
├── README.md                    计算、规格、修复前后证明过程（11 节规范）
├── driver.cu                    独立可复现 CUDA 驱动源码
├── buggy.ptx / fixed.ptx        修复前与修复后实际验证的 PTX
├── BuggyPtx.lean / FixedPtx.lean 通用 parser/exporter 生成的源 AST
├── Kernel.lean                  程序、启动几何、布局、Pre/Post 与 Pre 可满足性
├── SourceProof.lean             源 PTX 解码、存储校验与 `decodeSourceLaunch` 对应
├── DirectParameterProof.lean    固定入口参数直接读取前缀证明
├── StepRules.lean               通用单步与复合指令执行规则
├── Buggy*Proof.lean             修复前反例构造（违反 Post 但满足 Consistent ∧ Complete）
├── Fixed*Proof.lean             修复后全称正确性及联合非空洞性证明
├── Proof.lean                   汇总端到端源码级证书
├── Certificate.lean             对全部导出证书执行 `#print axioms`
└── export_kernel.py             PTX 与源 AST 一致性检查适配器
```

公共模型范围、信任边界与证明流程说明见 [STATUS](../Docs/STATUS.md)、[PROOF_WORKFLOW](../Docs/PROOF_WORKFLOW.md) 与 [TRUSTED_COMPUTING_BASE](../Docs/TRUSTED_COMPUTING_BASE.md)。
