# Lifted graph sections and clean core receipt

Lean 4.19.0 (6caaee842e94). All source files and reported claims remain scoped to the named interfaces.

- LiftedGraphSections0543 verifies, with supplied routes from a root and explicit reversible transport laws, that a chosen root item extends to a global section exactly when every based loop fixes that item. It proves route independence at that item and pointwise uniqueness without a Choice operator. Every item extends exactly when all based transports are path-independent on all root items. The explicit fixture fixes one item and flips two others, so one section need not imply universal path independence.
- FreeGraphTransport0543 constructs those transports from a typed graph with given forward and inverse edge reads. It derives append and reversal laws by finite path recursion; no coordinate system, abelian group, or stipulated path-independence. Both modules' named assertions report no additional Lean axioms. Root routes remain given; arbitrary noninvertible partial transport is separate.
- ObservationAction0541 gives maximal compatible test preservation for arbitrary unary actions on a state type. Every compatible preorder is representable by principal positive tests. ContextualJoinResidual0537 proves insertion-oriented weakening and contraction give join; even the left insertion law alone plus a total right residual forces universal comparison. These are scoped theorems in the host logic.
- Clean integration (successive bounded invocations from one empty source snapshot): all 1,541 modules compiled including DeductiveReadoutIntegration0521. The baseline source manifest SHA-256 is `b0dacad65d67dd3f525d2358b68e0f73a9b5e4389e7783ad233171c8a6699fc1`; exit-map digest `c354b88f4571a868c6e54d3d670f75a5bd24d0ca01925b7862a3f56b34a3ba73`. A further 16 then 3 modules compiled incrementally from source against that verified bank: ProofCommonsCore0542 covers 1,557; ProofCommonsGraphCore0543 covers 1,560, with exit 0. The first extended core source manifest digest is `a2d1f6d107c506b09a40a17b16e9fa757d61c42974253fa41c922132720a4cee`; final incremental graph verification digest `1fd9a0382c2cb983c2a284b82f07d0a3ade431eac9a26ada2d84f52c6a5b2d80`. This covers named active closures and toolchain, not every archive file or Git index path.

```
7a9f3b1546cac4d1fb8b382adf0fe4aa7fca59570a25dbf73dc99c52c9e163a4  ContextualJoinResidual0537.lean
91859c74865edd52e05568b7da8bf03639b829f97c8648201362a854ca98cdba  ObservationAction0541.lean
231468bcf02ff04479a2e089f4752b30403c255b95ec030234842c209abf3d65  ProofCommonsCore0542.lean
17f784e1edc7b2420b0af044681c0622ad2583e1e3ab6c982c49ed775faf9665  LiftedGraphSections0543.lean
40382c760f01b9a3c5001e5ffe737e1c951b4921d9638b6ddd55e6a0085278c8  FreeGraphTransport0543.lean
3553a492733bfcb42b8392fb83433fed672f50a94bbdddd3fc40a610e1285f17  ProofCommonsGraphCore0543.lean
```
