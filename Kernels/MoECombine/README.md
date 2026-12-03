# MoECombine：合并两个专家的输出

这是三 Kernel MoE 的第三阶段：将两个专家的输出矩阵逐元素相加。每个 token 只选择一个专家，专家阶段应当把未选中专家的对应行写成零，所以相加后的结果就是所选专家的线性层输出。这里独立证明“两个矩阵相加”，尚未把它与专家 PTX 的证明组合成完整 MoE 定理。

## 计算与线程映射

输入 E0、E1 和输出 Y 均为 N×H 的 row-major f32 矩阵：

\[
Y_{i,j}=E0_{i,j}+E1_{i,j}.
\]

线程的列、行分别为 blockIdx.x·blockDim.x+threadIdx.x 和 blockIdx.y·blockDim.y+threadIdx.y。每个有效线程写一个元素；行或列越界就退出。grid.z=block.z=1 保证不会出现只在 z 坐标不同、却写同一元素的线程。

## PTX 实现

[kernel.ptx](kernel.ptx) 保存全部 29 条实际指令。[Ptx.lean](Ptx.lean) 是固定 parser 导出的完整 AST；[Proof.lean](Proof.lean) 的 source_program、parameter_layout、program_admitted 分别检查程序译码、32 字节 ABI 和统一准入。

五个参数是 E0/E1/Y 的 u64 指针以及 N/H 两个 u32。程序先计算坐标并检查边界，再计算 4·(i·H+j) 字节偏移，读取两个 f32，执行 add.f32，写回并退出。源码 PC 24/25/27 分别是两次读取和写回；对应的事件时钟是 25/26/28。有效线程 29 步退出，行越界和列越界分别在 16、18 步退出。

## 规约与适用范围

[Kernel.lean](Kernel.lean) 给出 Params、Pre、Post。Pre 包括合法二维启动、输出覆盖、u32 坐标不溢出、ABI 初始字节、两个输入矩阵的实数字节，以及共享 arena 的对齐、互不交叠和地址不回绕。N=0 或 H=0 合法，届时没有输出元素。

三个实际访问的缓冲区是 arena 的 6/7/8，物理分配为 7/8/9；物理分配 3 保留给本次 launch 的私有参数。其余六个全局缓冲区也在观察域中。共享 arena 位于 [MoEPipeline](../MoEPipeline/README.md)，组合 Kernel 自身的 PTX、规约、地址证明和全部专用证明保留在本目录。

## 证明过程

1. MemoryRegimeProof、MemoryOriginProof、MemoryGraphProof 从实际解释器证明：完整执行中的普通全局访存都是对齐的 4 字节；参数不被写入；完成事件使 Observer 与写入建立因果关系。由此先证明 noMixedSizeRace，不以预期参数值为前提。
2. ParameterByteProof、ParameterValueProof 用原有 Consistent 的同一个见证，从初始 ABI 字节恢复全部参数。没有额外固定 Oracle 参数的策略。
3. CoordinateProof、GuardProof、AddressProof、ActiveBodyProof 展开实际指令。ThreadDataProof 汇总为三种完整轨迹：行越界、列越界、有效线程的两次读取、加法和写回。
4. AddressArithmeticProof、BufferAccessProof 把位向量地址连接到合法物理字节。MemoryEventsProof、ActiveAccessProof 证明整图只写物理分配 9，因而输入无人改写。
5. InputValueProof 使用读来源、Value Agreement 和初始输入字节，推出实际读取值等于两个输入矩阵的元素。
6. OutputThreadProof、OutputWriteProof 证明每个输出元素存在唯一写线程。CorrectnessProof 再由 API 完成、Observer 和同一见证的内存约束恢复最终字节：

~~~lean
theorem universal_correctness ... (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete) :
    Post p first second e.observe := ...
~~~

## 存在性与内存保持

ConstructiveBodyProof、ConstructiveRunRules、ConstructiveRunProof 从合法参数、回答和访问正向执行 PTX，不预设 Complete。WitnessExecutionProof 为每个满足 Pre 的输入构造实际 Oracle，所有线程在 29 步内退出；提前退出线程的状态随后冻结。

WitnessObservationProof 为九个全局缓冲区建立完整观察域。后续 Witness*Proof 检查事件归属、程序点唯一性、顺序、实际单写者、参数与输入读值、输出 Observer 的来源。NonvacuityProof 将这些证据交给未修改的 IndependentWriterWitnessRules，得到全部 22 项同图约束及：

~~~lean
theorem joint_nonvacuity ... (pre : Pre p initial first second) :
    ∃ e : ObservedExecution (kernel p profile initial),
      Consistent e ∧ e.execution.Complete := ...
~~~

[PreSatisfiabilityProof.lean](PreSatisfiabilityProof.lean) 的 demo_pre_satisfiable 对 N=3、D=2、H=2、4×4 个线程及任意输入矩阵证明 Pre 可满足，包含实际越界线程。[FrameProof.lean](FrameProof.lean) 的 unmodified_global_bytes 证明所有已分配、物理分配不为 9 的全局字节保持原值。

## 验证记录与边界

全称正确性、逐 Pre 联合非空洞性、Pre 可满足性和 frame 的专项 Lean 检查均已通过；整合复查记录见 validation.json。检查入口为：

~~~bash
bash scripts/run.sh python -I Kernels/MoECombine/export_kernel.py --check
bash scripts/check.sh
~~~

这是独立重建的 PTX。采用论文的精确实数浮点抽象，没有证明 IEEE 误差、NaN 行为、GPU 实测、一般终止性或 UB-freedom。完整三 Kernel MoE 还需要专家循环闭环，以及实际 observe 内存和私有 ABI 更新的阶段间交接证明。


This integrated public checkpoint passed full isolated source/build/export/proof/axiom regression at 2026-12-03T17:27:08.886282+00:00. Complete three-kernel MoE remains pending.


最新三阶段组合与本目录全部证明于 2026-12-03T19:46:32.517778+00:00 通过完整隔离回归。三 Kernel MoE 当前已闭环；前述旧检查点状态仅作历史记录。
