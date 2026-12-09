# Kernel 证明流程

每个 Kernel 的实际代码、规格与证明都在同一目录；[目录规范](../Kernels/README.md)给出文件用途。默认读者熟悉论文，README 解释具体计算和推导。

1. 在 `Kernel.lean` 定义实际程序、几何、布局、原始 Pre/Post，提供独立 Pre 实例。
2. 从 `kernel.ptx` 导出 `Ptx.lean`，在 Lean 中核对统一解码、准入和启动配置；不能把 AST 导出成功当作程序对应证明。
3. 在任意 Oracle 和有限步数下分解真实轨迹，处理分支、循环不变量及事件来源。
4. 对任意同图 Consistent/Complete 执行，从公共内存与协议规则确定实际读取和集体结果，推出计算值，再通过 Observer 得到 Post。
5. 对每个 Pre 启动构造一个实际候选、有限步数、Oracle 及同图 rf/co/匹配，验证完整 Consistent 与 Complete。
6. 检查全称正确性、逐 Pre 联合非空洞性及 Pre 可满足性；审计全部最终定理的逻辑公理依赖。

证明目标的量化关系：

```text
∀ K, Pre(K) → ∀ e, Consistent(e) → Complete(e) → Post(observe(e))
∀ K, Pre(K) → ∃ e, Consistent(e) ∧ Complete(e)
∃ K, Pre(K)
```

具体 Lean 类型和规格参数以各 Kernel 源码为准。这些公式不声明一般终止性、模型对硬件的完整包含关系或 IEEE 数值误差界。

扩展时按需要增加公共引理；固定尺寸、矩阵布局、线程配置和源码位置证明保留在各 Kernel 目录。自动化只能生成可由 Lean 核查的证明，不增加接受公理。

## 寄存器投影与完整状态目标

较长的纯计算前缀可先证明寄存器等式 (prefix n).registers = registerProjection n，仅展开操作数所需的寄存器计算，再在完整状态的 evalOpcode 目标上复用该等式。随后用实际 step/run 连接定理得到真实程序轨迹。投影函数只用于证明计算；最终一致性、完成性与输出证书仍检查统一公共模型的完整执行。Ampere 的共享地址初始化使用了这种方法，原 PTX 和 Pre/Post 保持。

## 当前代码入口

定义和统一约束从 `Common.PTX` 或对应模型子模块导入；使用侧通用推导从 `Common.Proof` 及所需子模块导入。每个 Kernel 的专用轨迹、PC、布局和原始规约只在自己的目录内使用。`Common/Proof/Correspondence` 提供规范表达比较，不替换公共 Consistent。
