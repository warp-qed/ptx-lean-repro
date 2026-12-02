# Elementwise：逐元素仿射映射

这是根据论文 Elementwise 应用描述独立编写的 18 条指令实现；不是作者未公开的原始 PTX。

**当前状态：源码对应、统一模型准入、参数槽位推导和具体 Pre 可满足性已通过完整回归。实际运行轨迹与参数读事件连接已通过完整回归。全称正确性已通过完整回归；逐 Pre 非空洞性仍在编写，尚不计入已闭环 Kernel。**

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
5. 为每个满足 Pre 的启动构造实际运行及全部 CandidateConstraints 的共同见证。

第 1 步已通过完整回归，第 2–4 步已通过完整回归；第 5 步仍未完成。全称正确性不自动给出合法完成执行的存在性，不将其标成迁移闭环。

## 检查与文件

`Ptx.lean` 是固定通用 parser 的语法导出；`export_kernel.py --check` 检查它与本目录 PTX 的一致性。
全部专用布局、初始化、轨迹及证明都留在本目录。

在 hina 的项目隔离环境运行 `bash scripts/check.sh`。
当前检查结果不构成 IEEE 数值精度、外部 PTX UB 或完整目标/ABI 对应认证。
