# Ampere original-Pre diagnostic in the current reconstruction

The theorem in Kernels/AmpereTiledMatmul/BootstrapCounterexample.lean establishes a
Consistent and Complete actual execution of the unchanged 109-instruction source,
under its original admissible launch Pre, whose observed result violates Post.
The same graph and one witness discharge all 22 CandidateConstraints.
This is a reconstruction-model diagnostic, not a counterexample to an unavailable
author artifact or a hardware experiment. It prevents claiming Ampere universal
correctness under the current definitions. No semantic definitions, admission,
Pre/Post or validated async components were weakened to obtain this result.

Evidence: 64 actual threads; CTA0 96 steps/thread, CTA1 111; 1632 raw events,
2304 observation sites and 3938 graph events. A/B contain ones and K=16, so the
specified C[0,0] is 16. Actual C[0,0] observed is 0. Actual graph events 393 and 8
are an unordered 16-byte read and 4-byte store overlapping A offset 512. The
noMixedSizeRace guard fails, while MMA, ldmatrix, full-CTA barriers, async identity,
ownership, origins, SC/RF/CO endpoint and other construct obligations all hold.

Paper comparison: [v1 §3.3](https://arxiv.org/html/2611.04447v1#S3.SS3) places launch
parameters in G and guards value agreement and memory axioms on no mixed-size
races. [§4](https://arxiv.org/html/2611.04447v1#S4) reports a 94-instruction Ampere
application. Our 109-instruction source is independent; no byte identity is
claimed. These public statements alone do not determine how the author's
interpreter represents ld.param, so they do not justify silently adding a fixed
parameter axiom or excluding this candidate from public Consistent.

Next: inspect exact launch/parameter semantics against primary sources and any
available artifact, preserve this regression diagnostic, and distinguish any
proposed semantic alternative from an established PTX inclusion result. The
public Consistent API and its 22 constraints remain unchanged.
