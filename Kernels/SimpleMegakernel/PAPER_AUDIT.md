# 论文结果对应检查

kernel.ptx 的原子分发主体与固定论文版本的 12 条指令一致，另有 3 条入口参数加载。audit.py 从 PTX AST 独立枚举三个具体输入的 SC 指令调度，并用错误常量、错误票据条件和拆分原子操作进行对照。结果仅是辅助检查，不证明弱内存语义的完备性。

当前形式证明位于 Kernel.lean、SourceProof.lean、DirectParameterProof.lean、Proof.lean。使用公共 PTX 模型、实际入口参数字节和同图的完整 CandidateConstraints；导出全称正确性、逐 Pre 的联合非空洞性及 Pre 可满足性。旧局部解释器及其旧导出器已移除。

paper_audit.json 保存独立检查结果与本次源码哈希；Lean 检查记录另见 References/simplemegakernel-direct-parameter-check.json。
