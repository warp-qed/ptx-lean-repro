# 参数初值与混合尺寸竞争：Ampere 接入审查

这是正在处理的证明依赖，**尚未宣称完整 Kernel 反例或论文错误**。

现有 CandidateConstraints.memory 将源唯一性、值一致性和内存公理统一置于
noMixedSizeRace → EnabledMemoryLaws 之下；RF 端点检查本身不保证读取的值。
Ampere 的参数决定复制地址、循环和输出范围，而其 16/8 字节复制、2 字节矩阵读取、
4 字节输出写入的适用性证明又需要这些参数。因此不能直接照搬全为对齐 4 字节访问
的 ScalarMatmul 参数恢复步骤。

[组件诊断](../../Tests/MemoryModel/ParameterBootstrap.lean) 由 Lean 检查：
一个普通字节图具有 8 字节读与 4 字节写的混合尺寸竞争，此时受保护的内存公理成立，
但独立的参数读值可以不同于初值；被读取的参数物理字节没有写入。
这个图没有被证明来自实际解释器，也没有完整一致性见证；它仅说明“当前内存公理
单独足以恢复参数值”这一推导不成立。没有增加异步测试程序、Observer 或存在性见证。

规范依据与尚需澄清之处：

- [论文 §3.3](https://arxiv.org/html/2611.04447v1#S3.SS3) 将启动参数放在 G 中，同时全局保护读值保证。
- [PTX §5.1.6.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#kernel-function-parameters)
  定义通过 ld.param 读取的只读启动参数；其实际存储位置可能位于 global，因此不能把状态空间标签当作物理不别名证明。
- 作者原始 Lean 实现未找到，尚不能确认其参数绑定具体如何实现。

后续核查启动 ABI/参数绑定，而不是修改本例目标或削弱现有模型：
不得假设 oracle 参数正确，不得将 noMixed 直接加入本例 Pre，不得全局取消内存公理的保护条件，
不得固定单 CTA/单 warp、删循环或缩减复制宽度来避开问题。
任何通用启动参数规则都必须明确说明物理别名/实际写入、初值来源、与组件一致性的关系，
并重验全部既有 Kernel 与异步证明。当前公开 Consistent 尚未添加这种规则。


### 已核查的参数绑定候选：未接入公共模型

隔离的固定输入检查原型已证明：unconstrained 模式等于原解释器，已退出的 checked run 精化到原 run。该方向不证明每个 ISA 允许执行都被 checked 语义包含，因此不能据此收紧 Consistent。原型未加入公共模型，也未用于 Ampere Pre 或迁移计数。参数只读、无实际写入与全局混合尺寸竞争保护条件之间的语义关系仍待解决；没有宣称论文有误或已有完整实际 Kernel 反例。


## 实际解释器与完整统一见证的诊断（完整回归通过）

[执行构造](../../Tests/Execution/ParameterBootstrap.lean) 和
[一致性证明](../../Tests/Execution/ParameterConsistency.lean) 将上述依赖推进到真实公共解释器。
两 CTA 各一线程执行同一份 7 指令程序，产生一个 8 字节全局读和一个 4 字节全局写。
证明二者在完整 cause 下双向无序，因而确有混合尺寸竞争；
同一个 ObservedExecution、同一个 ConsistencyWitness 满足全部 22 项 CandidateConstraints，
并同时满足 KernelAdmitted、Consistent 和 Complete。

参数读取来自实际 ld.param.u64 的字节事件；其返回的参数字节为 0，固定初值为 1。
还证明实际写入仅落在全局分配 1，参数分配 0 的该字节没有任何写入。
因此不能把这里的参数差异解释为一次参数写入或其他物理别名写入。
全局混合尺寸竞争使原有受保护的 MemoryAxioms 不提供源和值保证；
该证明利用原定义的条件，不删除或替换任何约束，不修改求值器。

这是一份刻意含竞争的最小模型诊断。它没有满足任何论文应用的 Pre 的证明，
也没有证明 Ampere 中存在相同的完整执行，不能据此声称论文有误或已有 Ampere 反例。
其结论限于：当前统一 Consistent 本身不能无条件推出“未被写入的参数必读到初值”。
Ampere 仍须解决参数恢复与排除混合尺寸竞争之间的依赖；没有将正确 oracle、
noMixed 或固定参数策略加入 Pre/Consistent。固定输入检查原型仍保持隔离。

上述新诊断与全部既有证明已于 2026-12-03T07:10:18.088453+00:00 通过完整隔离回归，仅依赖三条标准公理。原组件诊断和全部既有异步验证保持保留。
