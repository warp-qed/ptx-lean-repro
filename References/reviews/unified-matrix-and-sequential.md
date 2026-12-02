# Unified WGMMA and sequential execution

This integration uses the unchanged WGMMA evaluator and the same
CandidateConstraints graph and witness as the other admitted instructions.
It does not constitute a Hopper application proof or a complete PTX/target
correspondence certificate.

## Actual WGMMA execution to its guarded result

WgmmaDataRules proves both directions between successful evalWgmma and a
snapshot of its actual scale-d, A operand reads, B descriptor and reads,
accumulator reads, oracle D values, emitted events and next registers.
The snapshot has no matrix-product premise.

WgmmaExecutionRules locates that exact issue record in the graph generated
by any Consistent, Complete run. The existing WgmmaProtocol supplies its
actual 128-thread group. Only the original computed
wgmmaGroupSynchronized guard permits the matrix-result conclusion:
no mixed-size race, actual register fence/wait lifetime safety and actual
untainted shared input reads. Insufficient synchronization continues to
leave the oracle result unrestricted.

The admitted backend forms are dense m64nNk16, N=8,16,...,256, f16/bf16
multiplicands and f32 accumulators. Both register-A/shared-B and
shared-descriptor-A/shared-B are decoded, with exact operand arities and
explicit sign and transpose operands. WGMMA fence, commit and full wait
share the original control rules and event-prefix preservation.

The current pending-count profile is 0..7, following NVIDIA's
warpgroup_wait wrapper at CUTLASS revision
3e81d0d41f8741918e7e4f83f37d219d0f3ea6dc,
include/cute/arch/mma_sm90_gmma.hpp, lines 54–65.
The PTX 9.4 prose says integer constant without spelling out this bound;
the wrapper bound is recorded as an explicit supported profile, not
presented as a quoted PTX prose constraint. Other families/read-only modes
and unimplemented forms fail admission explicitly.

## Sequential execution and obligations

SequentialExecution carries a checked SequentialPlan, as part of its
public type. The plan fixes one device/stream, distinct launch IDs and
stable global virtual-to-physical allocation mappings. Every history head
is an actual ObservedExecution with the original Consistent and Complete
proofs. The recursive incoming map is the head's actual observe.

SequentialStage.input copies incoming bytes for allocated global storage;
non-global/private/ABI storage receives that stage's private initialization.
The global_handoff theorem relates the successor's actual initial byte to
the predecessor observer payload. Contract composition then proves both
universal output correctness and existence for every admissible input map.
Concrete application Pre satisfiability is still an application obligation.

This interface rejects every TMA instruction, including unreachable ones,
until a separate cross-launch tensormap protocol exists. Generic API
completion must not be mistaken for descriptor-cache refresh. This is an
explicit current limitation to remove where the final paper scope requires
it, not a reduction of the final reproduction target.

## Validation and remaining work

The source fixture passes the pinned Python syntax parser, Lean's real
entry decoder and unified capability admission, preserving both WGMMA A
forms and fence/commit/wait. It asserts decoding/admission, not execution
correctness or existence for an uninitialized source example.

TwoThreadAdd and SimpleMegakernel retain their own complete kernel
directories and three proof obligations. The new integration passed a fresh full regression and theorem-dependency audit at 2026-12-02T15:31:09.756666+00:00. Scalar floating
admission, other necessary synchronization/proxy/async admission, remaining
paper applications, descriptor/layout semantic review and complete
source/module/target/ABI correspondence remain unfinished. Existing async
semantics and verified proofs/tests are retained.
