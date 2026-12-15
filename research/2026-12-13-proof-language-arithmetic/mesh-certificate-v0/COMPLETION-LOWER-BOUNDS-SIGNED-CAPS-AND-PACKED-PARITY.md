# Completion lower bounds, signed caps, and packed parity

Lean 4.19.0 checkpoint, 2026-12-15 03:15 UTC. Five source modules independently compiled, with 41 printed declarations reporting no axiom dependencies.

- [Accepted continuations](SpikeContinue.lean) and [sharp protocol bound](SpikeProtocol.lean): any compatible rational value can complete a viable prefix by a single bound reported on both sides, followed by a valid tail. Computationally located compatible points also admit a continuation. Thus even protocols required to be correct only on accepted streams cannot emit earlier than the midpoint reader. The theorem permits arbitrary deterministic state and observation of each full ordered row and its index, and the reader attains the bound. It does not cover random indexed access, errors, runtime, or bytes.
- [Signed variation](SpikeDirected.lean) and [height bound](SpikeSignedCap.lean): one strict ordinary upper test plus mesh supply is enough to derive an upper bound for all legal ordinates, even if sibling tags have negative values. Hold sibling tags fixed and bound the change from one varied tag. The dual lower test gives the other side, so ordinary integrability implies a strict rational box for all readings. No nonnegativity or global sampler is assumed.
- [Packed parity sweep](PowerPacked.lean): weighted parity rows are normalized to a Boolean list with one coefficient per physical bit and one right-hand-side bit. Packed XOR preserves solutions and shadows a whole weighted pivot sweep. Its logical coordinate count stays exactly m(n+1) for m rows of width n. This is not a peak-memory or full packed-recursion claim.

[Independent Lean replay](COMPLETION-LOWER-BOUNDS-SIGNED-CAPS-AND-PACKED-PARITY-REPLAY.txt).
