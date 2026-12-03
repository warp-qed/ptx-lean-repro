> 当前三阶段已闭环，见 [实际顺序组合审查](moe-sequential-closure.md)。本文保留较早组件检查点的范围与证据。

# MoE shared-arena components: integration review

The paper describes a two-expert, top-1, linear-layer MoE over three launches (v1 section4). The public primary sources do not provide the corresponding author PTX or detailed layout. This repository independently reconstructs20/54/29 instructions (103total), versus the paper's120. Routing explicitly consumes precomputed scores. No instruction-for-instruction author correspondence is claimed.

All three actual sources use the same nine-buffer global arena. Physical allocation3 is each launch's private ABI, distinct from global allocations0,1,2,4,5,6,7,8,9. Arena validity and global observation coverage are proved in Kernels/MoEPipeline. This layout is specific to this application and is not in Common.

Routing and combine have universal correctness, per-Pre same-candidate Consistent/Complete existence, independent Pre satisfiability and an allocated-global-byte frame. The routing Pre was extended from the earlier standalone three-buffer layout to explicitly describe and validate the other six buffers; the universal and existence results use exactly the same extended Pre. This is an application layout extension, not a new semantic parameter-binding policy.

Expert PTX includes the full selected D-iteration FMA loop and unselected zero-output path. The integrated checkpoint proves source/ABI/admission, arbitrary finite scalar memory regime and event origins, noMixed, actual parameter recovery, coordinates including expert z, and both bounds branches. Its whole-loop Post, per-Pre joint nonvacuity and Pre instance are pending.

The common additions are proof helpers parameterized by arbitrary kernels/environments with explicit static-profile and layout obligations. They introduce no instruction, admission form, fixed Oracle answer, new Pre policy, or weakened memory applicability condition. Consistent, ComponentConsistent, all22 CandidateConstraints and existing async implementation/proofs/tests are unchanged.

In the scalar proofs, noMixed is established before recovering parameters. Same-witness guarded memory laws then recover ABI values. Actual run/event classification establishes output-only writes, so input values follow from initial bytes. Unique output writers and completion-to-Observer causality establish Post. Constructive runs establish actual finite candidates, whose plain-event/ownership/point/order/read-payload/single-writer evidence constructs the same22-field witness.

StageBindingsProof checks actual same-arena launch bindings and SequentialPlan support only. It is not SequentialStageContracts or an actual three-launch derivation. Expert closure and actual predecessor.observe handoff, frame-based input/weight preservation, and private-ABI initialization remain necessary. Complete MoE remains unproved and is not counted as a paper application closure.

The five existing target closures and four of seven paper application families remain unchanged. Ampere retains the original-Pre diagnostic blocker; Hopper and full semantic correspondence are pending. No IEEE numerical, GPU execution, termination or UB-freedom claim is added.

Full isolated public-tree regression passed at 2026-12-03T17:27:08.886282+00:00. All previous target closures, both MoE component closures and the retained Ampere diagnostic were checked from one frozen public source snapshot. Exhaustive dependency audits admitted only propext, Classical.choice and Quot.sound.
