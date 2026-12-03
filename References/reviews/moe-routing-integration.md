# MoE routing component: scope and integration review

Primary scope reference: https://arxiv.org/html/2611.04447v1 section 4 and https://sf-tensor.com/engineering/formalizing-ptx (checked 2026-12-03).
The paper describes two experts, top-1 routing, linear expert layers and combine across three launches; it reports 120 instructions. No author PTX or detailed MoE layout was found in those primary sources. This repository must not equate the independently reconstructed 20-instruction routing entry with the full application or claim instruction-for-instruction author correspondence.

The component consumes two precomputed score arrays, writes the expert index, and resolves ties toward expert zero. Its original Pre is unchanged across the universal proof and constructive existence proof. Parameters and scores are recovered through the unchanged guarded memory axioms after proving no mixed-size race on the actual complete graph. No extra parameter binding policy, launch assumption, or weakened consistency predicate was introduced.

The actual interpreter-generated candidate has the exact program, parameters, events and Observer domain in Kernels/MoERouting. Universal correctness covers arbitrary current Consistent Complete executions; existence is for each Pre, with a separate concrete Pre instance. Its frame theorem preserves allocated global bytes outside the route allocation.

Common/PTX/IndependentWriterWitnessRules.lean is a demand-driven proof helper for actual graphs with independent unique writes. It requires complete execution, plain events, ownership/program-point uniqueness, actual read payload sources, write uniqueness, and strict program/completion/write-to-read index ordering. It constructs the same 22-field CandidateConstraints witness. It does not apply to RMW counters or overwritten scratch memory. It adds no instruction, admission form or semantic constraint.

Remaining application work: one persistent global arena shared by all three launches; actual per-expert linear-layer PTX and loop proofs; combine PTX and proof; frame assertions preserving tokens/weights; SequentialPlan and SequentialDerivation using actual predecessor.observe; all-stage per-Pre existence and independent Pre satisfiability. None is supplied by merely assuming the successor Pre.

Existing async implementations/proofs/tests, interpreter, admission, memory axioms and all consistency definitions are byte-identical to the previous published main. Paper application closures remain 4/7; existing migrated full kernels remain 5. The routing component is tracked separately.

Full isolated public-tree regression passed at 2026-12-03T14:59:21.324404+00:00. All previous kernel proofs and Ampere diagnostic were freshly rechecked in the same source snapshot; only the standard three axioms were admitted by the exhaustive audit.

## Shared-arena follow-up

The preceding paragraphs describe the published standalone checkpoint. The subsequent nine-buffer extension, completed combine component and remaining expert/actual-handoff work are reviewed in [moe-pipeline-components.md](moe-pipeline-components.md). Original narrow-layout validation is historical evidence, not certification of the extended layout.

Full isolated public-tree regression passed at 2026-12-03T17:27:08.886282+00:00. All previous kernel proofs and Ampere diagnostic were freshly rechecked in the same source snapshot; only the standard three axioms were admitted by the exhaustive audit.
