# MoEExperts：两个专家的线性层

本目录保存三 Kernel MoE 的第二阶段。实际 PTX 已包含完整的 D 次 FMA 点积循环，以及未选中专家写零的路径。当前只完成源码、准入、参数恢复、坐标和边界分支的验证；完整点积 Post、逐 Pre 非空洞性和 Pre 实例尚未闭环。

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

## 规约与适用范围

[Kernel.lean](Kernel.lean) 给出完整程序与 Pre/Post。Pre 描述两个专家的二维输出覆盖、坐标不溢出、九缓冲区 arena 的有效性、参数字节、路由编号与实数输入/权重字节。

全部布局属于 MoE 这个应用，定义在 [MoEPipeline](../MoEPipeline/README.md)。本 Kernel 的参数、线程映射、状态、源码和专用证明均保留在本目录。

## 证明过程

目前已检查的链条为：

1. MemoryRegimeProof、MemoryOriginProof、MemoryGraphProof 将任意实际有限执行的访存形状、事件归属和退出时钟接到统一图，证明完整执行的 noMixedSizeRace；这一结论不先假定 Oracle 参数等于预期值。
2. ParameterProof、ParameterGraphProof、ParameterByteProof、ParameterValueProof 从真实参数加载及统一 Consistent 的同一个见证恢复九个 ABI 参数及实际寄存器。
3. CoordinateProof、CoordinateRunRules 验证八条 x/y 坐标指令及其正向执行。
4. ExpertCoordinateProof 验证源码 PC 17 的 blockIdx.z 读取，并由 grid.z=2 得到专家编号小于 2。
5. GuardProof 验证行列比较、条件分支及实际提前退出。

这些前缀证明尚不能推出整个点积循环的 Post。下一步需要建立实际循环寄存器、指针和累加器不变式，分类全部实际写事件，从输入未写入恢复实数读值，再证明所有有效输出的唯一写者与最终观察值。

## 存在性与附加结论

坐标和边界引理可用于后续正向执行构造；当前没有本 Kernel 的 joint_nonvacuity、最终 universal_correctness 或 demo_pre_satisfiable 定理，不把源码/前缀验证计为完整 Kernel 闭环。

路由和组合阶段已有的存在性证明不能替代这个阶段的执行与一致性见证。

## 验证记录与边界

已实现前缀的专项 Lean 检查和 PTX/AST 一致性检查通过；整合复查记录见 validation.json。运行：

~~~bash
bash scripts/run.sh python -I Kernels/MoEExperts/export_kernel.py --check
bash scripts/check.sh
~~~

这是按论文应用描述独立重建的源码，采用精确实数浮点抽象。没有声明与作者未公开 PTX 逐条相同，也没有完成硬件执行、IEEE 误差、UB-freedom、一般终止性或完整 PTX 语义对应认证。


This integrated public checkpoint passed full isolated source/build/export/proof/axiom regression at 2026-12-03T17:27:08.886282+00:00. Complete three-kernel MoE remains pending.
