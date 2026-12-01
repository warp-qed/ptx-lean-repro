# Warp special-register review

Pinned reference: [PTX ISA 9.4 §§10.4–10.5](https://docs.nvidia.com/cuda/archive/13.4.2/parallel-thread-execution/index.html#special-registers-warpid); archive hash is recorded in sources.lock.json.

The old pure geometric interpretations were incorrect. The specification says %warpid identifies a warp within a CTA, is shared by its threads at a given placement, and may change after preemption/rescheduling. A virtual warp index must instead be computed from tid/ctaid. %nwarpid is the maximum number of identifiers; it is not the launched CTA's warp count. The text does not justify a stronger claim of grid-wide uniqueness or a fixed identity.

The replacement separates geometric membership from externally sampled hardware metadata. Its witness is constrained by actual recorded samples; it is not a desired-result oracle and adds no memory ordering. Metadata epochs allow placement to change, without turning the weak-memory graph into an SC schedule. Every common candidate constraint now includes PlacementRules; no-read executions discharge them from event absence.

Open correspondence obligations: cvt and legacy special-register width forms; target/launch legality; review of metadata-epoch abstraction and hardware-capacity interpretation as a behavior inclusion argument. Passing Lean checks establishes the stated definitions/theorems, not these external obligations. No kernel is counted as migrated by this change.
