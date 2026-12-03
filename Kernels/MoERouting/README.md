# MoERouting：两专家 top-1 路由组件

这是三 kernel MoE 的路由组件：输入每个 token 的两个预计算分数，输出一个 u32 专家编号。它是独立重建的手写 PTX，**不是作者未公开的原始源码，也不等于完整的三 kernel MoE 应用**。专家线性层和实际跨 launch 组合尚未闭环；combine 已独立完成证明，不以本目录代替它们。

## 计算与线程映射

输入 score0、score1 为长度 N 的 f32 向量，Route 为长度 N 的 u32 向量。数学规约为

\[
r_i=\begin{cases}0&s_{0,i}\ge s_{1,i}\\1&s_{0,i}<s_{1,i}.\end{cases}
\]

相同分数选择专家 0。使用论文相同的实数浮点抽象，不涉及 NaN、IEEE 舍入或精度保证。1-D grid 中线程 i = blockIdx.x * blockDim.x + threadIdx.x 负责一个 token；i >= N 时退出。

## PTX 实现

[kernel.ptx](kernel.ptx) 的 20 条实际指令依次完成四个参数加载、线程编号与范围分支、两次分数加载、比较和选择、路由写回、退出。[Proof.lean](Proof.lean) 的 source_program 证明完整源码 AST 的译码结果就是 Kernel.lean 的 program；parameter_layout 单独核对 ABI，program_admitted 检查统一准入。

动态事件时钟与源码 PC 不同：两次分数读位于时钟 13、15，输出写位于 19；活动线程退出时钟 20，越界线程退出时钟 11。证明使用这些真实事件，不按期望答案预填事件图。

## 规约与适用范围

[Kernel.lean](Kernel.lean) 定义 Params、全局字节布局、Pre 和 Post。Pre 约束合法一维启动、覆盖范围与 u32 编号不溢出、九缓冲区共享 arena 不交叠、地址不回绕及对齐、28 字节 ABI 参数和输入实数字节。N = 0 允许，届时缓冲区对齐不构成额外前提。

当前物理分配 0、1、2 分别对应两组分数与路由输出；3 是私有参数区。其余六个全局缓冲区及其 D/H 维度由 Params.auxiliary 描述，整个布局复用 MoEPipeline.Arena，并由 Pre.arenaValid 约束。观察域覆盖九个全局缓冲区。静态阶段计划已检查相同 arena；实际跨 launch 的 Observer 交接证明仍未完成。

## 证明过程

1. ParameterProof、ParameterGraphProof 从真实 ld.param 推出参数的类型、字节编码及入图事件，此时不假定 Oracle 参数值正确。
2. DispatchProof 至 ThreadDataProof 展开真实单线程执行：任何 Complete 执行只有活动路径或越界退出路径；活动路径读取两个实际 Oracle 分数并产生对应选择和写事件。
3. MemoryEventsProof 与 MemoryRegimeProof 在整张图上分类所有访存。参数区不被写入；其余普通全局访存都是对齐的 4 字节；API 完成使 Observer 与写入有因果关系。因此完整执行没有 mixed-size race，原有内存公理的保护条件成立。
4. ParameterValueProof 利用原有 Consistent 的同一个见证恢复所有 ABI 参数；ActiveAccessProof 随之确定读写的物理分配，并证明两组输入无人写入。没有新增固定参数策略或额外输入一致性约束。
5. InputValueProof 从未改写的初始字节恢复两个真实分数。CorrectnessProof 证明每个输出字节仅有一个写者，Observer 只能读到它的值，得到全称 Post：

~~~lean
theorem universal_correctness ... (pre : Pre p initial score0 score1)
    (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete) :
    Post p score0 score1 e.observe := ...
~~~

这覆盖当前模型所有一致且完成的执行，不仅是构造用的那一个执行。

## 存在性与内存保持

ConstructiveRunRules、ConstructiveRunProof、WitnessExecutionProof 正向构造实际解释器执行：活动线程 20 步退出，越界线程提前退出后状态冻结。WitnessObservationProof 覆盖九个全局缓冲区的全部已分配字节。WitnessStructureProof 至 WitnessPositionsProof 核对程序点唯一性、归属、顺序、读值来源和唯一写者。

[NonvacuityProof.lean](NonvacuityProof.lean) 将这些实际证据交给通用 IndependentWriterWitnessRules，构造 rf、co 和全部 22 项 CandidateConstraints；该辅助引理没有改变一致性定义。最终 joint_nonvacuity 适用于每个满足本目录 Pre 的启动，而非仅一个测试点：

~~~lean
∃ e : ObservedExecution (kernel p profile initial),
  Consistent e ∧ e.execution.Complete
~~~

Proof.lean 的 demo_pre_satisfiable 对具体合法布局和任意两组实数向量证明 Pre 可满足。[FrameProof.lean](FrameProof.lean) 的 unmodified_global_bytes 还证明：任意已分配且不属于输出分配的全局字节，其实际 observe 值仍等于 initial。它用于后续组合中的真实内存传递。

## 验证记录与边界

全部实现、PTX、规约和专用证明均在本目录；通用见证及标量执行证明引理位于 Common；三阶段专用共享布局位于 MoEPipeline，本 Kernel 的专用内容仍在本目录。

在 hina 的项目隔离环境运行：

~~~bash
bash scripts/run.sh bash -c 'source scripts/env.sh; lake build'
bash scripts/run.sh bash -c 'source scripts/env.sh; lake env python -I scripts/check_proofs.py --group core'
~~~

原三缓冲区版本的公开工作树完整回归于 2026-12-03T14:59:21.324404+00:00 通过。当前九缓冲区扩展的专项检查已通过，整合复查以 validation.json 为准。不宣称完整 MoE、作者源码逐条对应、GPU 实测、终止性、UB-freedom 或完整 PTX 语义对应已完成。


This integrated public checkpoint passed full isolated source/build/export/proof/axiom regression at 2026-12-03T17:27:08.886282+00:00. Complete three-kernel MoE remains pending.


最新三阶段组合与本目录全部证明于 2026-12-03T19:46:32.517778+00:00 通过完整隔离回归。三 Kernel MoE 当前已闭环；前述旧检查点状态仅作历史记录。
