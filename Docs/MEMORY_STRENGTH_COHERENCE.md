# 内存 strong/scope 与逐字节 coherence 核对

固定来源为 [PTX ISA9.4 / CUDA13.4.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)。这里审核[原子性和 SC 条款比较](ISA_MEMORY_AXIOMS.md)所依赖的部分基础定义，不把数学表达对应当作完整硬件行为认证。

## strong qualifier 与作用域

[MemoryStrengthSpecification](../Common/Proof/Correspondence/MemoryStrengthSpecification.lean)直接列出当前表示的 strong 内存限定符：relaxed、acquire、release、acq_rel、volatile。依据[§8.4 Table20](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#operation-types)与[§8.4.2](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#volatile-operation)，volatile 的有效作用域为 sys，其他 strong 限定符使用显式声明的作用域。

~~~text
effectiveScope(a) = some s
  ↔ StrongQualifier(a.semantics) ∧ ISADeclaredMemoryScope(a, s)
~~~

effective_scope_iff_isa_strong_memory_scope 对任意属性成立。另一个证明明确限定：只有属性 wellFormed 时，strong qualifier 才等价于“存在有效作用域”；缺少作用域的 malformed relaxed 操作不会由比较接口自动补全。mmio 未表示，不由该定义隐式支持。

ISAScopeContains 按[§8.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#scope)展开 CTA、cluster、同 device 与 sys 参与者集合，并与当前 includesParticipant 双向对应。CTA/cluster 身份包含 grid 和 device；gpu 作用域容许同设备其他 grid 的线程。非 sys 作用域不能包含其他设备线程；论文的合成观察者只在 sys 作用域内。

memory_moral_strength_iff_explicit_scopes 把当前内存 moral-strength 的第一项展开为：

~~~text
po(x,y) ∨ po(y,x)
∨ (StrongMemoryScope(x,sx) ∧ StrongMemoryScope(y,sy)
   ∧ y 的执行者属于 sx ∧ x 的执行者属于 sy)
~~~

因此，同线程的 weak 操作仍可能满足这一项；跨线程时必须满足双方 strong 与相互作用域覆盖。proxy 相等与全部读写分量的完整区间条件仍单独保留。volatile 的 system scope 本身不会生成 release/acquire 或 SW。

## coherence 必须联合比较

[CoherenceOrderSpecification](../Common/Proof/Correspondence/CoherenceOrderSpecification.lean)按论文的逐物理字节表示，声明[§8.9.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#coherence-order)与[§8.10.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#coherence-axiom)的以下义务：

| 义务 | 保留的条件 |
| --- | --- |
| 严格偏序 | 每个字节的 co 无自边且传递 |
| 合法来源 | 每条边两端都是该字节的实际写入或初始化 |
| 初始化 | 显式初始来源先于该字节的实际写入；这是论文初始化表示 |
| moral-strength 比较 | 同一字节的两个不同写入，满足展开后的 moral-strength 时必须可比较 |
| 因果一致 | 同一字节的两个写入有因果顺序时，co 必须采用该方向 |
| 竞争排除 | 共同访问该字节、虚拟重叠且竞争的两个写入，两个方向都不能有 co |

coherence_bundle_iff_isa_per_byte_specification 证明它与原有四个 coherence 字段的合取双向等价，保持同一图、rf/co、po 和实际逐字节 cause。

重要衔接是：原 CoherenceRaceFreedom 对所有竞争操作对声明排除，而规范表述针对竞争写入。逆向证明使用 co 的合法来源条件；若某条 co 边存在，两端必然已经是该字节的写入，因此不能因只检查写入对而漏掉错误边。这里没有给读取补写入分量，也没有新增候选筛选。

CandidateConstraints.isa_per_byte_coherence_guarantees 由同一个已接受候选的原 memory 字段取得整组规范。Consistent.isa_per_byte_coherence_guarantees 保留该 witness 和原 noMixedSizeRace 蕴含；没有加强 Kernel Pre，也没有移除 mixed-size 保护。

## 认证边界

[§8.2.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#overlap)按虚拟地址交集定义操作 overlap，并用物理位置描述完整重叠。[§8.6](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#proxies)要求不同虚拟别名通过 proxy fence 建立顺序。当前完整区间与物理起始位置/声明宽度、地址 alias-proxy 条件的联立表达已有[双向比较](ALIAS_MEMORY_STRENGTH.md)，所需映射由全部实际运行分量的已分配性质推导；完整硬件映射与跨proxy协议仍未认证。

coherence 比较保留逐字节索引，未把不同字节的 co 合并为一个无索引操作顺序。通信分量投影、合法 RMW 内部 FR 及原法则下 red 的 Table20 分类已有[比较](COMMUNICATION_CORRESPONDENCE.md)；独立完整通信语义、alias/proxy 与同步/完成协议的 ISA 对应仍待核对。

本次没有更改解释器、准入、22项候选约束、原10个 Kernel PTX/Pre/Post、MoE 组合或异步语义。实际检查与来源闭包复用范围以 [validation.json](../validation.json) 为准；完整模型和整体语义可信性标志仍为 false。
