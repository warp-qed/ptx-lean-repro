# Elementwise：逐元素仿射映射

这是根据论文 Elementwise 应用描述独立编写的 18 条指令实现；不是作者未公开的原始 PTX。

**当前状态：源码对应、统一模型准入、参数槽位推导和具体 Pre 可满足性已通过完整回归。实际运行轨迹与参数读事件连接已通过完整回归。全称正确性已通过完整回归；逐 Pre 非空洞性及联合定理已通过完整回归，已计入当前统一模型迁移闭环。**

## 计算与线程映射

输入为长度 N 的 x，两个标量 alpha、beta；输出为

`y[i] = alpha * x[i] + beta`，`0 <= i < N`。

浮点遵循论文的 exact-real f32 抽象。第 `(block, thread)` 个线程计算
`i = blockIdx.x * blockDim.x + threadIdx.x`；`i >= N` 时直接退出。

## PTX 与规约

[kernel.ptx](kernel.ptx) 的五个参数均经实际 ld.param 读取：
x/y 指针、N、alpha、beta。参数槽位地址来自源码声明，和参数里存放的值分开。

| 参数 | 槽位偏移 | 大小 |
| --- | --- | --- |
| x / y | 0 / 8 | 各 8 字节 |
| N | 16 | 4 字节 |
| alpha / beta | 20 / 24 | 各 4 字节 |

规范参数区大小为 32 字节；28–31 的填充字节保持任意。

[Kernel.lean](Kernel.lean) 中的 Pre 约束几何结构、线程覆盖、
u32 索引无溢出、全局缓冲区对齐/不回绕/互不重叠，以及 ABI 和输入初始字节。
N 为 u32，允许 N=0；输出初值和其他初值不预设为正确答案。

Post 要求每个输出的四个符号字节编码上述实际仿射结果。
所有执行、访存、Consistent 和 Observer 都使用公共模型。

## 证明过程

[Proof.lean](Proof.lean) 包含源码、准入、Pre 和实际运行轨迹；[CorrectnessProof.lean](CorrectnessProof.lean) 包含统一内存模型上的全称正确性。起始证明包括：

- `source_program`：PTX 经公共解码器得到本例执行的同一指令列表。
- `parameter_symbols_from_source_layout`：五个槽位地址来自参数声明的规范布局。
- `parameter_allocation_has_padding`：参数区包括对齐填充。
- `program_admitted` / `kernel_admitted`：程序使用当前统一模型已支持的指令。
- `initialFor_pre`：给定合法几何/布局后，初始化实际输入和 ABI 字节即可满足 Pre。
- `pre_satisfiable`：一个 CTA、两个线程、N=2 的具体合法布局可容纳任意两个实数输入和 alpha/beta。

后续依赖顺序是：

1. **已通过完整回归**：complete_run_normal_form 从任意 oracle 的完成运行提取活动/退出两条实际轨迹。五次参数 load 的类型、编码、oracle 查询和事件均由实际求值推出；活动线程额外进行一次真实全局 load、精确实数 FMA、一次真实 store，非活动线程直接退出。这里尚未假设 oracle 读取的参数或输入值等于初始内存，后续必须用同一 Consistent 证明它们。

   complete_parameter_read_in_graph 将参数读事件接到原全局图。index_word_no_wrap / index_injective / output_thread_index 分别处理 Pre 中的 u32 不溢出、线程索引唯一性、每个输出索引的线程覆盖。
2. **已通过完整回归**：先证明参数区无写入、无污染，以及整个候选图无混合大小竞争，再启用同一 Consistent 见证中的原内存公理，推出五个参数的实际读值。
3. **已通过完整回归**：由真实参数和实际分支恢复 x/y 访问范围，证明所有写入只落到 y；x 无写入、无污染，实际输入 load 的值由初始字节和 realBytes 的唯一性确定。
4. **已通过完整回归**：实际 FMA 得到仿射结果；索引唯一性及程序点唯一性给出输出字节的唯一写入，API 完成因果链将该写入连接到任意合法 Observer。universal_correctness 对任意 Pre 输入、任意 Consistent 且 Complete 的实际候选执行和任意合法观察域推出 Post。
5. **已通过完整回归**：[NonvacuityProof.lean](NonvacuityProof.lean) 为每个满足 Pre 的启动构造实际 oracle、18 步运行、覆盖全部全局字节的观察域，以及一套 rf/co/空 sc 与构造匹配。读取来源从实际事件中选择：参数和 x 来自初始内存，输出观察来自真实唯一 store。全部 22 个 CandidateConstraints 字段使用同一个最终候选图和关系见证，没有删减字段。端点选择所用的 baseGraph 与最终图具有相同的 reads/writes，witness_reads_same_endpoints / witness_writes_same_endpoints 以定义相等证明这一点。

   joint_nonvacuity 对每个 Pre 输入给出合法且完成的执行；correctness_and_nonvacuity 将其与全称正确性组合。输出及其他未约束字节的初始值仍任意；不把某个输入的样例执行充当逐输入存在性。

上述五步已于 2026-12-02T18:13:10.733181+00:00 通过完整隔离回归。Elementwise 已完成当前统一模型下的全称正确性、逐 Pre 非空洞性和 Pre 可满足性闭环。完整论文范围与外部语义对应仍待完成。

## 检查与文件

`Ptx.lean` 是固定通用 parser 的语法导出；`export_kernel.py --check` 检查它与本目录 PTX 的一致性。
全部专用布局、初始化、轨迹及证明都留在本目录。

在 hina 的项目隔离环境运行 `bash scripts/check.sh`。
当前检查结果不构成 IEEE 数值精度、外部 PTX UB 或完整目标/ABI 对应认证。
