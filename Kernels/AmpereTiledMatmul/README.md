# Ampere tiled matrix multiplication

当前状态：**实现与证明接入中，尚未完成端到端迁移**。不计入已迁移 Kernel 数量。

这是论文 §4 Ampere 应用的独立重建：f16 输入 A（行主序 M×K）、B（列主序 K×N），
f32 输出 C；每 warp 计算一个 16×8 tile，K 每次推进 16。
要求 16∣M、8∣N、16∣K，K=0 保留并应输出零。

论文报告 94 条指令；作者原始 PTX/Lean 源码尚未找到。本目录为 109 条的独立源码，
没有声称与作者源码逐条一致，也没有通过加入空指令对齐计数。
它使用相同的公开应用机制；最终仍需完成全部正确性和非空洞性证明。

## Kernel 做什么

一个一维 CTA 包含 W 个完整 warp。warp 的 tile 编号为：

    tile = blockIdx.x * W + warpRank
    tileRow = tile / (N/8)
    tileCol = tile % (N/8)

超出 (M/16)*(N/8) 的 warp 整体退出。当前 Pre 支持 1≤W≤32，
包含多个 warp/CTA 和退出的空闲 warp；没有固定成单 CTA 或单 warp。
矩阵字节地址使用 u64，不额外要求矩阵总元素数能放入 u32。

每 CTA 分配 768*W 字节动态 shared memory，每 warp 独占其中 768 字节：
前 512 字节是 16×16 的 A tile，后 256 字节是列主序 16×8 的 B tile。
每个 lane 用一次 16-byte 和一次 8-byte cp.async 覆盖这两块数据。

每轮真实 PTX 依次执行：

1. cp.async → commit_group → wait_group 0。
2. 第一次 bar.sync，使所有 warp lane 的复制结果对 tile 读取可见。
3. A 的 ldmatrix.x4、B 的 ldmatrix.x2，以及 mma.sync.m16n8k16。
4. 第二次 bar.sync，确保这一轮的读取结束后，下一轮才覆盖 shared buffers。
5. A/B 全局指针各推进 32 字节，K 索引推进 16；循环继续。

每个 lane 最后将四个 f32 累加器写回实际 C 地址。
计算按论文的精确实数抽象进行，未声明 IEEE 舍入误差性质。

## 本目录结构

| 文件 | 内容 |
| --- | --- |
| kernel.ptx | 全部独立重建源码，包括真实参数读取、分支、循环和两个 barrier |
| Ptx.lean | 固定 parser 导出的完整源码 AST |
| Kernel.lean | 109 条公共指令、启动/ABI/内存布局、Pre/Post、真实参数前缀定义 |
| Proof.lean | 源码对应、准入、Pre 可满足性、fragment 布局及已完成的实际参数读证明 |
| export_kernel.py | 生成或检查本目录源码 AST |
| test_frontend.py | 检查源码形状、目标、参数与动态 shared 声明 |

全部专用定义和证明位于本目录。解释器、事件图、内存公理和协议使用 Common.PTX，
没有专用 Consistent、简化 heap 或预设正确的 oracle。

## 证明过程与当前实际缺口

以下阶段义务于 2026-12-02T22:57:13.287130+00:00 通过隔离 Lean 专项与完整回归：

- 完整源码经公共 decoder 对应本目录 109 条 program，保留 f16 的显式 raw-half 解释。
- 公共统一准入；六个 ABI 参数的真实大小与偏移。
- 一般 K 及 K=0 的具体 Pre 可满足实例，输入实数矩阵任意。
- A/B 的 row supplier、ldmatrix fragment 与 MMA 片段逐元素对应，复制分工覆盖输入 tile。
- 任意完成线程的六次实际 ld.param、原始 oracle 回答、状态前缀与最终图中的参数读。

尚缺真实分发/循环/复制/矩阵数据轨迹、共享缓冲区复用的同图因果关系、
全称矩阵 Post，以及逐 Pre 的同图 Consistent∧Complete 见证。

实际语义审查问题：参数读取目前也受全局 noMixedSizeRace 条件保护，而证明
不同尺寸复制/矩阵访问的适用性又依赖正确参数。这一依赖必须先解决，不能把
参数 oracle 正确或 noMixedSizeRace 偷放进本例 Pre。当前只有组件层诊断和规范
核查，不宣称已证明完整 Consistent 反例，也未擅自改变公共内存保护条件。

参考：[论文 §3–§4](https://arxiv.org/html/2611.04447v1)。

本轮完整回归已通过；全称正确性与逐 Pre 非空洞性仍未完成，不计入迁移数。
