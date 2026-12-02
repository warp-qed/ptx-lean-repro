# cp.async data and group completion: targeted semantic review

Baseline: PTX ISA 9.4, CUDA 13.4.2. The normative HTML hash is pinned in
[sources.lock.json](../sources.lock.json). This is a partial review, not a
full-model or hardware correspondence certificate.

| Normative point | Implementation and checked distinction |
| --- | --- |
| Global-to-shared copies use sizes 4/8/16; cg requires 16. | AsyncCopy retains size/cache/operands. CpAsyncData tests all ca sizes and cg rejection. |
| A short source is zero-padded; an ignored source is not read. | CpAsyncDataEvidence correlates the actual oracle/accesses. Partial-prefix, zero-tail and zero-source/no-query tests use symbolic bytes. |
| Data operations are outside issuer po. | cpAsyncEvents uses asynchronous origins; issue/read/write identities are preserved in arbitrary graph contexts. |
| Commit batches previous uncommitted issues, including an empty batch. | firstCommit uses actual po; commitsBefore counts actual commit events. |
| Wait N completes older groups beyond the most recent N; wait_all commits then waits for zero pending. | Computed ranks distinguish wait0, wait1, empty recent groups, no commit, and same-instruction commit/wait phases. |

Sources: [instruction and source extent](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async),
[commit](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-commit-group),
[wait](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-wait-group-cp-async-wait-all),
[asynchronous operations](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#asynchronous-operations).

The common provenance theorems invert one actual evaluator success. They do
not accept a desired output or a completed-transfer callback. The fixture
programs have finite separate allocations. PTX export/body-decoding checks
bind the positive and negative group cases to those interpreter programs.

The uncommitted fixture additionally proves its write has no outgoing
copy-base path, of any finite length. This excludes an accidental ordering
shortcut from event enumeration. This is a copy-component statement, not a
claim about every proxy-aware relation or a complete memory-consistent weak
execution.

Still open: review of byte-level interaction with overlapping accesses and
taint/mixed-size rules; joint weak-memory witnesses; full source/ABI/target
admission; remaining proxies/constructs; final paper Consistent and
sequential-kernel composition. The local fixture graphs use placeholder
rf/co. Lean source checking and axiom audit are recorded separately in
validation.json. No application migration or UB/hardware proof is claimed.

A subsequent byte-payload check recovers the constructor sizes and payload
identities. CpAsyncDataEvidence.positive_byte_transport proves equality of
each copied source/destination byte at the same relative index, with a zero
tail. The zero-source theorem gives no read/query and an entirely zero
destination. evalCpAsync_byte_transport exposes this directly from evaluator
success. These are payload-correspondence proofs; interaction with racing
accesses, full causality and instruction granularity remains separate.

The ordinary-copy joint weak witness is now provided by
[the stale-copy regression](../../Tests/Execution/CpAsyncWeak.md). Its one
actual complete graph satisfies every current CandidateConstraints field
and an independently proved noMixedSizeRace, with an actual uniform race and
stale output. Other weak patterns, a classical non-SC litmus and the broader
correspondence/admission gaps above remain open.


### 等待后旧值否定回归

新增 CpAsyncVisibility 通用引理和 CpAsyncWait 实际PTX/step对照。actual write → computed full group wait → post-wait generic load 对每字节生成既有完整cause。相同0/99数据布局下，独立noMixedSizeRace加上实际唯一写和未污染读取，使任何rf/co都不能令旧值轨迹满足当前MemoryAxioms。该结论不等同于完整Observer同步存在性或硬件对应验证，既有target/ABI/粒度复核缺口仍保留。


### 普通copy的mbarrier追踪

依据PTX9.4 §8.9.1.1、§9.7.15.16.18–19：.noinc需预先计入到达数；默认形式只增加pending而非下期expected；arrival异步、仅发布被追踪copy。新增通用实际eval来源及发布引理和acquire/relaxed PTX对照，证明实际同对象历史与控制协议。relaxed结论仅排除特定acquire发布关系，不夸大为完整cause不存在。默认形式完整生命周期、轮询、联合RF/CO/Observer和source/ABI/target准入仍待完成。


### Bulk-group .read 完成边界

按PTX9.4 §9.7.10.28.6.2，.read仅等待源读（及可选descriptor读），不保证目标写完成/可见。新增实际outgoing 16字节PTX/step/group rank对照和逐字节公共来源引理。full/read使用相同数据传输，完成差异由actual wait记录和actual memory事件读字段推导；未加入mbarrier控制事件。真实kernel的source generic→async前置同步、联合RF/CO/Observer和完整准入尚未完成。


### 同步消费者的联合非空回归

实际ObservedExecution、全局Observer覆盖、rf/co、全部当前组件约束、独立noMixedSizeRace、computed group completion及逐字节cause与输出0在同一e/w上联合构造。与先前未等待可读99、等待后99被共同内存公理排除形成三项对照。普通copy wait不会因简化因果证明而被删除；新的条件等价引理完整保留其base completion边。本项仍非最终Consistent、任意输入正确性或硬件证明。


### 实际 bulk.read buffer 重用与 store 源准入

按PTX9.4 §9.7.10.28.6.2及§9.7.10.11：源读完成后，可对已读取shared字节做后续generic覆盖，需使用实际bulk完成的async→generic规则；.read不完成目标写。新增实际mov+寄存器st路径和逐字节cause/非raceAt对照。核对发现前端曾接受立即数store；现拒绝该AST，保留合法命名寄存器，并提供u32/u64负例。内部ScalarStore构造器仍使用一般Operand，完整kernel/source准入尚未完成；本次修正不代表全部ISA形式已审计。


### 同步回归从存在性到全称性质

新增证明将 oracle/有限步数/合法Observer域/关系与匹配见证全部量化，不对调用方要求正确payload或load值。只使用实际退出、现有computed group/full wait及共同内存规则，导出固定输入例的输出0与input frame；独立noMixedSizeRace在启用内存法则前完成。与原联合见证合并为正确性加非空性。该进展解决这个回归的“只构造期望oracle”缺口，未解决任意输入参数化、最终Consistent、source/ABI/target/UB及硬件对应问题。
