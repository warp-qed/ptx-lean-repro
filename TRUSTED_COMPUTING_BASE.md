# 信任边界与可证明结论

当前结果是所编码数学模型内的 Lean 定理。它们不能自动转化为任意真实 PTX 或 GPU 二进制的正确性证书。完整模型与规范的语义包含关系仍未认证；状态见 [model-status.json](model-status.json)。

## 检查器与数学依赖

| 项目 | 已有证据 | 仍需信任或另行证明的内容 |
| --- | --- | --- |
| Lean 4.35.0 Kernel | 证明源交给固定版本 Lean 检查 | Lean Kernel、运行它的工具链及机器正确实现其功能。 |
| Mathlib | 固定 revision 见 [lake-manifest.json](lake-manifest.json) 与 [sources.lock.json](References/sources.lock.json) | 数学定义/库定理的解释符合所需数学对象；依赖安装/缓存来源核验不替代源码证明检查。 |
| 逻辑公理依赖 | 全项目环境枚举及 #print axioms；仅允许 propext、Classical.choice、Quot.sound | 使用这三项 Lean 标准公理；自定义公理、占位证明和 native_decide 不属于允许的证明捷径。 |
| 内存模型“公理” | MemoryAxioms / CandidateConstraints 中的普通定义与命题 | 它们不是 Lean axiom 声明；其与 PTX 规范的对应需要独立语义审核。 |

检查入口为 [scripts/check.sh](scripts/check.sh)；证明源检查与全环境依赖审计由 [check_proofs.py](scripts/check_proofs.py) 实现。分阶段隔离回归必须记录源码快照、逐阶段结果和覆盖范围。旧缓存、历史通过记录或某个局部 fixture 不能替代当前变更所需的检查。

## PTX 到程序 P 的边界

通用源语法 parser、导出器和 AST 来自固定版本 TxVerify 工具；来源、哈希与许可见 [UPSTREAM.json](Frontend/vendor/tx_verify/UPSTREAM.json)。复用它们不等于复用或取得论文作者模型。

每个 Kernel 保存原 PTX、生成的 Ptx.lean、专用解码适配器与源码哈希检查。Python→Lean 边界有执行式 fixtures，Lean 中也检查具体解码结果；但 parser 和 serializer 本身尚未经过形式化验证。哈希只能绑定被检查的文件，不能证明解析正确。

当前通用 entry 解码、类型与操作数检查、统一准入，以及各 Kernel 的专用参数/布局检查承担不同职责。完整 PTX module、ABI、目标 SM/版本及全部修饰符验证尚未完成。拒绝未知形式是能力边界，不能据此宣称已实现整个 PTX ISA。

## 语义定义的边界

- 指令的 PC、寄存器、Oracle 消耗、字节/事件生成及匹配必须与规范相符。Lean 能证明定义的推论，不能自行证明定义选对了。
- Consistent 保留同一图上的原22项约束；全局 mixed-size race 保护、taint 例外、scope、虚拟别名和非传递 proxy cause 都是实际定义的一部分。为了证明某个输出而收紧 Oracle 或删除保护条件，会改变待验证模型。
- 浮点值按论文使用精确实数与符号字节片段；实数零的特殊编码、half/BF16 寄存器片段及矩阵布局不能当作已验证的 IEEE 位模式实现。数值误差、NaN、舍入与量化效果不在现有定理内。
- TMA tensor-map 使用抽象描述符；与 CUDA 驱动实际字节编码的对应未证明。WGMMA descriptor 地址/单位/swizzle 的规范对应仍有待审查范围。
- 普通 cp.async 与 bulk 的访问分解粒度仍需规范包含性复核。不能仅因一种分解更容易证明就采用它。
- entry 参数的宿主输入含义与当前 guarded memory reads 的对应仍未解决；Ampere 原 Pre 诊断保持有效，不能把别的项目的参数实现当作修复正确性的证明。

定义与准入范围的具体对应见 [PAPER_MAPPING.md](PAPER_MAPPING.md) 和 [ISA_MAPPING.md](ISA_MAPPING.md)。历史局部 TwoThreadAdd/SimpleMegakernel 文件保留供对照；当前闭环使用同目录 UnifiedKernel/UnifiedProof 与公共 Consistent，局部模型结果不替代这些证书。

## 从模型到实际 GPU

论文方法仍依赖 ISA 级 UB-freedom、ptxas 和 GPU 硬件正确实现 PTX 等外部假设。当前没有证明这些假设，也没有在本项目执行 ptxas 汇编或 GPU 实机测试。原论文的硬件结果不能充当本仓库的运行结果。

全称正确性覆盖任意满足原 Pre 的启动、任意 Consistent 且 Complete 的候选及相应有效观察域；它不证明所有运行都会终止。逐 Pre 非空洞性只证明至少有一个共同一致且完成的执行。Pre 可满足性还需单列，不能用它替代执行存在性。

取得作者 artifact 后仍需核对源码、launch 范围、数值抽象和规约；目前的独立重建及内部证明不能作为作者工程逐项等价的证据。
