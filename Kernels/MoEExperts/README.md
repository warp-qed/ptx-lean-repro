# MoEExperts：两个专家的线性层

本目录保存三 Kernel MoE 的第二阶段。实际 54 条 PTX 的完整 D 次 FMA 循环、未选中专家写零、越界退出都已连接统一公共模型。全称正确性、每个原 Pre 的同图一致且完成执行、独立 Pre 实例及全局 frame 已通过专项整合检查；当前公开工作树的完整隔离回归已通过（2026-12-03T19:46:32.517778+00:00）。

## 计算与线程映射

Route 为长度 N 的 u32 专家编号，X 为 N×D 输入，W0/W1 为两个 D×H 权重矩阵，E0/E1 为两个 N×H 输出。规约是：

\[
E_{e,i,j}=
\begin{cases}
\sum_{k=0}^{D-1}X_{i,k}W_{e,k,j},&e=Route_i,\\
0,&e\ne Route_i.
\end{cases}
\]

grid.z=2、block.z=1，blockIdx.z 选择专家 e。x/y 两个方向计算输出列和 token 行，每个有效线程负责一个 (e,i,j)。行列越界时退出；D=0 时点积为空和，结果为零。

## PTX 实现

[kernel.ptx](kernel.ptx) 含 54 条指令，所有循环和分支均在文件中。[Ptx.lean](Ptx.lean) 保留完整源码 AST；[Proof.lean](Proof.lean) 检查译码、指令数、60 字节 ABI 和统一准入。

九个参数为 Route/X/W0/W1/E0/E1 六个 u64 指针以及 N/D/H 三个 u32。程序选择专家权重和输出指针，读取路由，先将累加器置零。路由不匹配时直接写零；匹配时逐 k 读取 X 和权重、执行 fma.rn.f32、推进地址和计数器，循环后写回。

实际执行分四类：行越界、列越界、有效但未选中专家、有效且选中专家。最后一类保留 D 次真实循环；其他三类也包含在全称定理及存在性构造内。

## 规约与适用范围

[Kernel.lean](Kernel.lean) 给出完整程序与 Pre/Post。Pre 描述两个专家的二维输出覆盖、坐标不溢出、九缓冲区 arena 的有效性、参数字节、路由编号与实数输入/权重字节。

全部布局属于 MoE 这个应用，定义在 [MoEPipeline](../MoEPipeline/README.md)。本 Kernel 的参数、线程映射、状态、源码和专用证明均保留在本目录。全称证明不固定 Oracle；只有存在性证明选择用于构造见证的读值。

## 证明过程

1. MemoryRegimeProof、MemoryOriginProof、MemoryGraphProof 将任意实际有限执行的访存形状、事件归属和退出时钟接到统一图，证明完整执行的 noMixedSizeRace。这一步不先假定 Oracle 参数等于预期值，因此参数恢复不循环依赖自己。
2. ParameterProof、ParameterGraphProof、ParameterByteProof、ParameterValueProof 从真实参数加载及统一 Consistent 的同一个见证恢复九个 ABI 参数。CoordinateProof、CoordinateRunRules、ExpertCoordinateProof 和 GuardProof 接着确定 (e,i,j) 与实际分支。
3. 同目录的循环证明从真实状态建立地址、计数器和累加器不变式。第 k 次迭代前，累加器为前 k 项点积，输入指针为 X 的 (i,k)，权重指针为 W_e 的 (k,j)。读操作及 FMA 都由公共 step 执行。
4. 实际事件分类证明所有写只落入 E0/E1 的物理分配 7/8。Route、X 和权重无人写入，故同一个一致性见证把真实读取绑定到原 Pre 中的输入；从而循环不变式给出选中专家的点积，另一专家写零。
5. 输出线程映射的唯一性给出每个输出唯一的写事件。公共 API 完成因果和 Observer 读值引理把该写的字节值传到最终观察。最终入口为 [CorrectnessProof.lean](CorrectnessProof.lean) 的 universal_correctness。

\[
Pre \land Consistent(e)\land Complete(e)
\Longrightarrow Post(observe(e)).
\]

这里的 Consistent 是公共定义，所有 22 项 CandidateConstraints 均保留；没有用较弱的组件谓词替代最终结论。

## 存在性与附加结论

[NonvacuityProof.lean](NonvacuityProof.lean) 的 joint_nonvacuity 对每个满足原 Pre 的启动，构造实际有限线程运行、有效全局观察域及同一候选上的完整一致性见证。构造覆盖全部四类控制路径，并逐项证明 22 项约束；正确性和非空洞性由 correctness_and_nonvacuity 合并。

[PreSatisfiabilityProof.lean](PreSatisfiabilityProof.lean) 的 demo_pre_satisfiable 接受任意合法路由、输入和权重，给出 N=3、D=2、H=2 的原 Pre 实例。两个专家 CTA 各含 4×4 个线程，其中包含实际越界线程。这是 Pre 非空的独立证明，不把一个固定输入当作全称正确性。

[FrameProof.lean](FrameProof.lean) 证明物理分配 7/8 外全部已分配全局字节保持原值，供后继阶段交接使用。

## 验证记录与边界

完整源码与证明的冻结整合检查已通过，依赖仅含标准 propext、Classical.choice、Quot.sound；公开完整隔离回归已通过（2026-12-03T19:46:32.517778+00:00）。机器可读记录见根目录 validation.json。

~~~bash
bash scripts/run.sh python -I Kernels/MoEExperts/export_kernel.py --check
bash scripts/check.sh
~~~

这是按论文应用描述独立重建的源码，采用精确实数浮点抽象。没有声明与作者未公开 PTX 逐条相同，也没有完成硬件执行、IEEE 误差、UB-freedom、一般终止性或完整 PTX 语义对应认证。
