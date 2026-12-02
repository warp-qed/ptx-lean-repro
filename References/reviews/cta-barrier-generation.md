# Full-CTA sync: source, invocation identity and unified admission

Primary sources: [paper v1 §3.5](https://arxiv.org/html/2611.04447v1), [PTX ISA 9.4 §9.7.15.1](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-bar). This review concerns the Ampere/Hopper paper target; whole-target/UB correspondence is not certified.

The ISA defines full-CTA participation when the count operand is omitted, resource identifiers 0–15, and bar.sync as the aligned alias of barrier.sync. The decoder preserves the alignment qualifier and admits only the verified full-CTA sync spellings. Named-count, arrive, reduction and other missing forms remain explicit errors.

## Existing implementation finding

The backend already emits an arrival and a return from one sync instruction. Their canonical points are (same thread, same instruction, slot/phase 0/0) and (same thread, same instruction, slot/phase 1/1).

The old FullCTABarrierRules required an own earlier arrival in the return generation, but did not require that arrival to belong to the same invocation. A Lean-checked four-event example with two invocations satisfies those old conditions while assigning the second return the first arrival's generation. This is an overapproximation, not a demonstrated false correctness theorem; the old unified admission rejected all CTA barriers. It nonetheless loses the current-round visibility needed when the Ampere kernel reuses shared tiles.

## Necessary integration

Keep resource bounds, own arrival, unique arrival, increasing arrival generations, full-CTA readiness and the exited-thread exemption. Add pairedReturn: a return has canonical slot/phase 1/1 and a same-invocation canonical arrival with identical BarrierUse and generation. CandidateConstraints retains all 22 fields; its barriers field now includes this necessary condition.

A corrected matching for the same two invocations satisfies both the retained rules and the new pairing condition. The stale-generation matching is rejected. These tests use the public protocol definitions; they do not substitute expected memory values or a local consistency predicate.

The source gate accepts sync with omitted count, u32 resource register or a valid immediate, with the aligned flag retained. Unsupported forms fail even on unreachable program branches. Runtime resource/type failures remain actual faults and cannot pass CandidateConstraints.faultFree.

BarrierDataRules extracts the actual successful operand, validates its resource bound, reconstructs the two actual emitted events, and proves that query/register values are retained. RunEventRules uses this result for the actual newly admitted opcode, rather than treating the old rejection branch as a preservation proof. The source-export regression checks PTX text through the fixed parser, decoder and the same unified admission.

## Preserved scope and actual dependency

No asynchronous backend, completion/copy protocol, Observer or existing kernel specification is weakened. Existing component proofs with no CTA barrier events must continue proving the new condition in their empty-event case. All four migrated kernel certificates must be rechecked after the public change.

The next application dependency is the paper Ampere kernel's cp.async / wait / bar.sync / ldmatrix / MMA loop with reused shared storage. Nonessential asynchronous tests, boundary-property inventories and auxiliary Observer projects remain paused. Other synchronization/proxy and instruction families remain explicitly rejected until their own necessary protocols are connected.

Targeted build/source/admission/actual-event/generation checks passed; full regression pending.
