# 当前统一公共模型接入审查

固定入口参数版本，审查更新于2026-12-05。全部160个 Common 模块的当前哈希、import及运行时导入闭包见[机器清单](public-model-module-audit.json)。其中115个从 Common.PTX 可达，其余为按需证明/接口；该分类不是语义认证。当前全项目源码与既有测试回归已通过（按精确源码哈希复用依赖）。

## 统一Consistent与组件证明

当前定义仍是：

~~~lean
def Consistent (e : ObservedExecution kernel) : Prop :=
  KernelAdmitted kernel ∧ ComponentConsistent e

def ComponentConsistent (e : ObservedExecution kernel) : Prop :=
  ∃ w : ConsistencyWitness, CandidateConstraints e w
~~~

CandidateConstraints在同一个生成执行、Observer图及w上检查22项要求：硬件放置、FaultFree、事件所有权、普通/异步来源唯一性、RF/CO端点、SC结构、proxy形式、完整CTA barrier、mbarrier生命周期与因果兼容、bulk/copy-mbarrier完成、shuffle、MMA、ldmatrix、WGMMA及受保护的内存公理。没有为各Kernel选择一套不同的Consistent。

ComponentConsistent加上KernelAdmitted可通过原to_consistent提升到统一入口。已有迁移使用原执行与同一个见证；该提升不能补齐尚未实现或尚未证明可靠的语义。准入检查整个program，包括不可达指令；不能将失败指令静默跳过。

## 机制的实际接入与拒绝边界

| 机制 | 当前从源码/step到统一模型的接入 | 明确边界或实际缺口 |
| --- | --- | --- |
| 标量整数、谓词、分支 | 支持的16/32/64位形式进入统一eval/run；普通访存另含8位类型 | 64位源wide乘法等被拒绝；并非全部PTX整数指令 |
| 精确实数计算 | 已接入f32/f64支持形式、FMA、有序比较/选择及ex2.approx.f32 | IEEE舍入、NaN与浮点位重解释不在论文抽象中；不据此宣称数值精度保证 |
| 普通load/store与integer atomic | 实际字节footprint、Oracle、RF/CO、RMW及scoped语义接入同图 | floating atomics等未准入；动态对齐/地址有效性仍由解释器检查 |
| 参数/初始化 | 实际 ld.param 直接从固定 launch 镜像读取并保留字节事件 | 不消费 Oracle 查询，缺失或编码不合法即 fault；普通数据读值保留全局 noMixed 保护 |
| full-CTA barrier | 到达/返回、代次、完整成员与退出豁免接入 | named-count、arrive/reduction形式拒绝，不能仅看事件类型就视为支持 |
| shuffle | 四模式shfl.sync.b32、参与组与partner值接入 | shuffle不产生额外内存同步边；其他指令族未按名称视为支持 |
| 普通cp.async | 实际数据、身份、commit/full wait及cause已接入 | .cg仅16-byte组合；不能把bulk完成或copy-mbarrier当成普通copy组 |
| linear bulk copy | 已有non-tensor/non-multicast支持形式、weak/允许的relaxed scope、data与自身完成规则，**已准入** | route、barrier、cache/scope组合受foundationBulkCopyForm检查；其他bulk形式没有fallback |
| cp.async.mbarrier.arrive | 已有真实事件/增量和生命周期组件，generic/sharedCTA形式**已准入** | 其他space拒绝；仍不等于所有异步协议均已认证 |
| mbarrier/TMA | formValid显式控制及incoming noninterleaved tiled2D TMA已接入 | 其他TMA维度/模式不隐式降低到2D；逐copy完成phase与Hopper消费tile的端到端对应未证明 |
| ldmatrix/MMA | m8n8.b16支持加载及m16n8k16 half/BF16→f32已接入真实operand/供应线程与组规则 | 不是任意Tensor Core形状；Ampere 原 Pre 任意 K 多轮矩阵 Post 与逐 Pre 联合见证已闭环 |
| WGMMA | dense m64nNk16 half/BF16→f32的真实输入读、descriptor/swizzle、组与寄存器协议已接入 | 原同步/无竞争guard保留；Hopper矩阵Post与共同见证未完成 |
| fence/proxy | acq_rel/sc、alias、支持域双向async及generic↔tensormap release/acquire **已准入** | 对象范围、方向和scope仍检查；restricted/fabric等形式不支持；不能把同proxy标签当成任意因果边 |
| Observer | 实际全局allocated byte域、API边界及受同一内存规律约束的读值图已接入 | 没有使用最后写值回调代替RF/内存证明；guard失效时也不能强行固定Observer |
| 顺序Kernel组合 | actual observe→next initial global map，统一Consistent/Complete与一般正确性/非空洞性组合已实现 | 固定stream、全局布局一致且无中间分配/释放；当前SequentialPlan仍拒绝TMA，跨launch tensormap cache协议未实现 |

准入依据：[Admission.lean](../../Common/PTX/Admission.lean)。顺序接口依据：[Sequential.lean](../../Common/PTX/Sequential.lean)。表中的“接入”不表示有ISA允许执行包含于本模型的完整证明。

## 已迁移Kernel与最终定理

9个当前统一模型闭环：TwoThreadAdd、SimpleMegakernel、Elementwise、ScalarMatmul、FlashAttention、MoERouting、MoEExperts、MoECombine、AmpereTiledMatmul。每个都有原Pre下的全称Post、逐Pre同图Consistent∧Complete，以及独立Pre可满足性证明。实际三阶段MoEPipeline另有顺序组合证书，不重复计数。对应论文应用6/7类；TwoThreadAdd是基础案例。

HopperMatmul 不计入迁移数。Ampere/Hopper 分别是109/68条的独立重建源码，论文报告94/98条；作者原始artifact未找到，未声明逐条一致。

## 阻碍完整复现的实际问题

1. **固定参数与普通内存的边界。** 参数直接读取已消除原参数 Oracle 失败路径，Ampere 原 Pre/Post 已完成。普通内存仍需证明 noMixed 才能启用原内存规律；Hopper 的全局 guard 与共享数据闭环尚未完成，不能加入正确 Oracle/noMixed 等额外 Pre 字段。
2. **Hopper自身完成phase。** 当前已把四次prefill及全部启用refill的矩阵写入、自身complete-tx、真实stage对象、2048/256字节数和原控制历史连接到同一图；primary仍未绑定到消费者tile。组件诊断仅检查生命周期/归属/异步身份，没有证明完整Consistent接受错误phase。不得添加issue→implicit complete-tx BC捷径。详见[完成端点/phase边界](hopper-completion-endpoint-and-phase.md)。
3. **Hopper 矩阵消费者闭环。** 尚缺实际shared RF/value/untaint、安全buffer复用、全K/T累加、原矩阵Post和逐Pre共同见证。单独可达的写事件与已完成的输入layout证明不能替代这些义务。
4. **范围对应及组合缺口。** 完整qualifier/target/ABI对应未认证；跨launch TMA/tensormap协议当前明确拒绝。论文有意不形式化的Cluster Launch Control、未证明一般终止性与外部UB-freedom、IEEE数值和多GPU边界，应与本项目额外未完成项区分。

完整模型与语义可靠性认证标志保持false。后续以消除这些闭环障碍和完成必要机制为依据，不按新增定理数量判断进度。

后续范围更新：固定入口描述符已有独立的全称顺序协议及Hopper实际来源证明，见[协议复核](sequential-entry-tensormap-protocol.md)。本文原时点的TMA全拒绝记录不代表最新接口；可变global缓存历史仍未接入。

后续范围更新：固定入口描述符已有独立的全称顺序协议及Hopper实际来源证明，见[协议复核](sequential-entry-tensormap-protocol.md)。本文原时点的TMA全拒绝记录不代表最新接口；可变global缓存历史仍未接入。
