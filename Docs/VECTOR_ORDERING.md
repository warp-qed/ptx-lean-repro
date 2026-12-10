# 普通向量访问：分量身份与执行顺序

固定 [PTX ISA9.4 §8.2.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#memory-operations-on-vector-data-types) 将向量访问分解为等价的标量访问，分量按未指定顺序执行；[§8.9.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#program-order) 仍要求线程内的程序顺序。这里核对当前已支持的普通向量 load/store 如何同时表达这两点。

## 文件与证明入口

| 文件 | 职责 |
| --- | --- |
| [Finite.lean](../Common/PTX/Base/Finite.lean) | 公共 EventOrder 定义：每个分量具有一个互异的有限 rank。 |
| [VectorMemory.lean](../Common/PTX/Semantics/VectorMemory.lean) | 实际 load/store 求值；读取排列、检查整条向量并追加标量事件。 |
| [VectorComponentProvenance.lean](../Common/Proof/Execution/Memory/VectorComponentProvenance.lean) | 从任意成功执行推出分量的实际地址、宽度、分配和事件来源。 |
| [VectorOrderSpecification.lean](../Common/Proof/Correspondence/VectorOrderSpecification.lean) | 以独立的时间先后枚举比较 rank 表示，核对 Oracle 替换及实际事件 po。 |

## 为什么既有分量编号，又有 rank

设一条向量指令含 n 个分量。分量 i 决定地址 raw + bytes × i、寄存器和负载内容；它的执行位置另由 rank(i) 决定。事件依分量编号存入列表，但列表索引仅用于引用事件。

若执行前已有事件列表 L，则实际事件编号为 |L| + i。对应证明建立：

$$
\operatorname{po}(|L|+i,\ |L|+j)
\quad\Longleftrightarrow\quad
\operatorname{rank}(i)<\operatorname{rank}(j).
$$

因此两分量可以按 1、0 的顺序执行，列表仍保存为分量 0、分量 1；列表位置不会额外强制 0 在 1 之前。不同指令之间继续使用原 instruction 时钟，不改变公共 po 或异步事件的归属。

## 是否遗漏某些允许的顺序

用一个双射 σ 独立表示时间先后枚举：σ(k) 是第 k 个执行的分量。对应 rank 为 σ 的逆，即 rank(i)=σ⁻¹(i)。

rank_bijective 证明有限集合上的互异 rank 必然覆盖全部位置，因而没有重复或空缺；chronological 及两个逆映射定理从任意 EventOrder 还原枚举。every_sequence_represented 则将任意枚举变为 EventOrder，不限制为正序或逆序，也不依赖某个 Kernel 的尺寸。

## 顺序答案与数据答案

withEventOrder 只替换当前 query 的排列回答。其他 query 的回答逐点保持；每个普通 load 分量使用 query + 1 + i，确实不同于排列 query。readLoadValue 的保持证明也覆盖参数分支：固定入口参数仍直接读取实际 host 字节。

evalVectorLoad_any_order 和 evalVectorStore_any_order 从一条已经成功的实际指令出发，证明任意替代排列仍有成功执行。evalVectorLoad_program_order 和 evalVectorStore_program_order 则在实际结果事件上建立上述 po 等价；它们不要求预设 Consistent、正确数据或期望输出。

改变 po 后，rf/co 与同步关系可能需要重新选择，原候选甚至可能不再合法。因此这些结论不声称 Consistent 在任意换序下保持；所有结果仍由原来的统一约束判断。这里也没有将排列选择混同为实际硬件调度。

## 量化范围与剩余义务

结论针对当前普通向量求值函数的成功执行及其标量事件；图的 layout、rf、co 和 sc 不受此局部 po 比较额外限制。原向量形式准入、整条对齐/范围检查、分量地址检查、直接参数读取、22 项约束和 Kernel Pre/Post 均保持。

这不补齐 sink、b128、其他 packed 形式或集体矩阵/异步访问的分解，也不证明编译器、硬件或全部 ISA 行为包含关系。检查状态以 [validation.json](../validation.json) 的当前源码绑定为准；完整模型和语义认证仍未完成。
