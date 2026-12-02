# ScalarMatmul：每个线程计算一个矩阵元素

根据论文 §4 独立重建的 42 条 PTX 指令；不是作者未公开的原始源码。
当前已在统一公共模型下完成全称正确性、逐 Pre 共同非空洞性和独立 Pre 可满足性，完整回归时间为 2026-12-02T21:31:52.534670+00:00。
这里的完成范围是当前准入指令及同一图上的全部 22 项约束；完整论文模型及其余应用仍未完成。

## 计算、线程与内存

A 为 M×K、B 为 K×N、C 为 M×N，均按行存储，使用论文的 f32 精确实数抽象。

\[
r=\mathrm{ctaid.y}\,\mathrm{ntid.y}+\mathrm{tid.y},\qquad
c=\mathrm{ctaid.x}\,\mathrm{ntid.x}+\mathrm{tid.x}.
\]

合法线程计算

\[
C_{r,c}=\sum_{j=0}^{K-1}A_{r,j}B_{j,c}.
\]

行或列越界的线程直接退出。K=0 时不读取 A/B，将零累加器写入 C。
每个活动线程执行同一真实指令循环；其最短完成步数为 35+9K，行越界、列越界路径分别为 17、19 步。
全称定理允许任意有限完成候选，包含退出后任意长度的吸收后缀。

## 源码与规约

| 文件 | 本例内容 |
| --- | --- |
| [kernel.ptx](kernel.ptx) | 实际 PTX 源码 |
| [Ptx.lean](Ptx.lean) | 固定通用 parser 导出的源码语法树 |
| [Kernel.lean](Kernel.lean) | 公共解释器使用的程序、地址布局、Pre/Post 和线程轨迹标准形 |
| [Proof.lean](Proof.lean) | 源码对应、准入、Pre 实例、任意完成线程的实际轨迹 |
| [CorrectnessProof.lean](CorrectnessProof.lean) | 统一内存读值、循环累积、唯一输出及全称正确性 |
| [NonvacuityProof.lean](NonvacuityProof.lean) | 正向执行、同图关系见证、全部约束及共同非空洞性 |

六个参数全部由实际 ld.param 加载：

| 参数 | A | B | C | M | N | K |
| --- | --- | --- | --- | --- | --- | --- |
| ABI 字节偏移 | 0 | 8 | 16 | 24 | 28 | 32 |
| 字节数 | 8 | 8 | 8 | 4 | 4 | 4 |

参数物理分配大小为 40 字节；36–39 的填充不预设内容。
全局 A/B/C 和参数区域分别使用物理分配 0/1/2/3。

Pre 要求二维网格覆盖输出，两个轴的 u32 线程索引不回绕；实际非空矩阵缓冲区四字节对齐、地址不回绕且互不重叠，A/B 初始字节与参数 ABI 编码正确。
空区间不强行排序或对齐：K=0 的 A/B 未用指针可未对齐，也可位于 C 的虚拟地址范围内。
M/N/K 为 u32，矩阵字节偏移使用 u64；没有额外将矩阵总元素数限制在 2^32 内。
C 初值、ABI 填充及其他未约束字节任意。

## 证明路径

1. **从源码到实际线程。** parser 的语法树解码为 Kernel.lean 中的同一程序；逐条指令准入显式检查。对任意完成线程提取六次参数读取、坐标计算、两条退出分支或任意 K 轮真实 load/FMA/指针更新/回边，以及最后的 store/ret。
2. **先证明内存公理可用。** 实际全局访问均为对齐的四字节访问；参数区域无写入；C 写入经线程退出、kernelEnd 和 API 同步先于观察读取。由此证明 noMixedSizeRace，随后启用原有内存公理，未将该性质直接假设到 Pre。
3. **恢复实际参数与输入。** 同一 Consistent 见证的参数 RF 和初始字节恢复 A/B/C/M/N/K。由实际输出地址证明所有写入均落在 C，A/B 不被改写；实际每轮读事件再恢复 A[r,j] 与 B[j,c]。
4. **推进真实循环。** 第 j 轮入口的实际累加器满足
   \[
   \mathrm{acc}_j=\sum_{i<j}A_{r,i}B_{i,c},\quad
   p_A=A+4(rK+j),\quad p_B=B+4(jN+c).
   \]
   一次实际 FMA 得到下一轮前缀和。j=K 时得到完整矩阵积；不要求末轮之后不再使用的指针仍在缓冲区内。
5. **从实际写入得到 Post。** 二维覆盖为每个输出单元提供线程，坐标单射性与程序点唯一性给出唯一实际写事件。原有字节公理及 API/Observer 因果将该写入连接到最终观察字节。
6. **独立构造合法执行。** 从每个 Pre 输入正向构造参数与矩阵 oracle、读取历史和实际线程步数，先证明公共解释器完成执行。随后在同一最终图上构造 RF、初始来源到唯一实际写入的部分 CO、空 SC 和协议匹配，逐项证明全部 22 项 CandidateConstraints。未把 Post 或预设输出作为 Consistent 的接受条件。

三个对外结果是：

```lean
ScalarMatmul.universal_correctness
ScalarMatmul.joint_nonvacuity
ScalarMatmul.correctness_and_nonvacuity
```

其组合含义为：每个满足 Pre 的输入都有一致且完成的执行，并且所有一致且完成的执行都满足矩阵 Post。
独立的 pre_satisfiable 和 zero_inner_pre_satisfiable 保留了普通 K 与 K=0 的具体可满足实例，矩阵输入值仍任意。
所有本例专用 PTX、定义和证明均在本目录；公共目录只存放通用模型与引理。

## 检查

所有 Lean 检查仅在 hina 的项目隔离环境运行：

```bash
bash scripts/check.sh
```

检查涵盖源码导出、公共模型构建、全部保留测试、逐份重新编译的 Kernel 证明与全项目公理依赖。
最终定理仅依赖 propext、Classical.choice、Quot.sound；不使用 sorry、额外公理或原生判定公理。
[model-status.json](../../model-status.json) 和 [validation.json](../../validation.json) 记录当前证据与范围。
当前结果不包含 IEEE 精度、外部 PTX UB、所有指令覆盖或硬件语义对应认证。
