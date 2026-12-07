# 普通向量访存及标量实数一元指令

本记录对应本轮独立公共模型扩展；实际通过时间、源码哈希与回归阶段由检查记录填写。完整论文模型、完整 ISA 和作者源码身份仍未认证。

## 规范依据

- [论文 v1 §3.2–§3.3](https://arxiv.org/html/2611.04447v1)：带格式的精确实数抽象，以及一条指令可能消耗多个 Oracle 回答。
- [固定 PTX ISA 9.4](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html)：§8.2.4 的标量分解和未指定分量顺序，§6.4.1.1 的整条向量自然对齐，ld/st 的向量形式及版本限制；§9.7.3 的 neg、abs、rcp、sqrt、rsqrt、ex2、lg2 形式。
- 版本和来源哈希仍由 References/sources.lock.json 固定；不使用当前线上更新版本推断旧版本行为。

## 接入同一个模型

VectorMemory 定义普通向量 ld/st；Unified 使用同一个 Opcode、step、run 和事件图；Admission 校验整个程序。RegisterAccess、RunEventRules、OpcodeClockRules 与 OpcodePCRules 同时接入。现有22项 CandidateConstraints、内存公理的竞争/污染适用条件、Observer 与 Complete 均保留。

每个分量是实际标量 MemoryOperation，拥有各自 footprint、payload、slot。一次排列回答决定同一条指令内的 phase；列表下标只表示分量身份。不得把枚举顺序当作唯一硬件顺序，也不额外断言向量的整体原子性。

解释器先检查整条向量的对齐、连续地址映射、分配、无回绕及固定输入来源边界，再生成分量事件。标量对齐不能替代向量对齐；对齐失败不会提交部分事件或寄存器修改。存储的全部源值来自进入指令时的寄存器状态。

普通存储通过原来的可写空间与固定入口别名写入检查；限定符、resolved state space、作用域及操作 wellFormed 检查没有省略。

## 固定参数与 Oracle

标量 ld.param 完全沿用直接读取固定入口字节的实现，整个操作不查询 Oracle。向量参数的每个数据分量也由同一个 readLoadValue 直接解码固定字节，不从 Oracle 获取数据；它仍有一个排列回答，用于表示未指定的分量顺序。

因此不要把“参数数据不依赖 Oracle”误写为“向量参数指令的完整事件顺序不依赖 Oracle”。普通向量数据读取另为每个分量消费一次标量回答，并继续由实际 rf/co 和原有内存公理约束。错误排列、错误数据类型、缺失参数字节和非法映射直接失败。

## 当前普通向量范围

已表示 v2/v4 的 raw、有符号、无符号8/16/32/64位分量及 f32/f64；v8 限32位分量。32字节形式必须实际解析为 global，源码与 module feature 层检查 PTX8.8 / sm100 门槛。显式 param::entry 和 volatile.local 的版本检查保留。

当前入口接入非sink、目的寄存器互异的形式；整数/raw分量的较宽声明寄存器已由后续RegisterMemory接入。重复目的寄存器被明确列为未支持，不宣称它们在 ISA 中非法。以下仍是额外缺口：较宽PTX 寄存器的符号/零扩展及截断、支持的 sink 形式、b128 与其他 packed/wide 分解。不能因加入普通向量而宣称这些均已完成。

## 实数一元指令

复用既有 RealUnary、realUnary 及 evalScalar；不新增数值 Oracle，不改已有标量求值。源限定符保留在 FloatMode，Admission 按操作、格式及舍入/approx 组合检查。

接入无额外限定符的 f32/f64 neg、abs；rcp/sqrt 的 f32 approximate 与 f32/f64 显式舍入形式；rsqrt.approx.f32/f64；ex2.approx.f32 和 lg2.approx.f32。FTZ、饱和、packed 形式及其他未表示组合仍明确拒绝。

这仍是论文的精确实数语义：例如 reciprocal 为实数逆，sqrt 为 Real.sqrt，log2 为 Real.log x / Real.log 2。它不认证 IEEE 的 NaN、Inf、带符号零、非法定义域行为或近似误差；新增的源形式不扩大数值忠实性声明。

## 证据

通用事件分解证明直接从成功的 evalVectorLoad/evalVectorStore 提取所选排列和实际标量访问；状态保持证明用于统一 step/run 的现有通用证明。源码检查覆盖实际分量、限定符与拒绝路径；执行检查确认标量对齐不足以通过整条向量对齐，并检验反序排列。

所有已迁移 Kernel 的证书必须在这些公共定义下重新检查，才可更新当前源码证据。原始 Pre/Post、Kernel PTX、异步协议及既有证明不因本轮扩展而削弱。

本轮较宽声明寄存器传输、整条entry的访存/标量/地址/atomic声明类型检查及整数一元入口见[实现复核](declared-register-memory-and-source-types.md)。
