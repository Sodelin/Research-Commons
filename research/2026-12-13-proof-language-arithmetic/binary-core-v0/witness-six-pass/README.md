# Six witness-production checks

Stock Lean 4.19.0. These separate actual certificate production from mere existence, and coverage from an operation on already named inputs. Standalone modules can be run individually with `lake env lean witness-six-pass/File.lean` from the package root. Some standalone fixtures deliberately keep their original definitions to make their hypotheses explicit.

| Check | Result | Dependency that remains |
| --- | --- | --- |
| Directed gap | A supplied nonzero suffix witness establishes a unique direction and exact suffix up to structural Match. | An independent comparator for arbitrary free bodies traverses constructors. |
| Inverse search | A fixed enumeration and decidable test turn pointwise hit existence into one executable first-hit search with no uniform cutoff or axiom of choice. | Enumeration, decidability, actual hit existence, and an accessibility termination argument are required. |
| Ranked producer | Given an executable action that returns a witness or a strictly lower natural-rank subproblem with a witness lift, initial rank plus one fuel suffices; sharp example verified. | Decrease and the supplied rule are both essential; arbitrary descending relations need not be well-founded. |
| Reusable Church packet | A fold over evidence constructors emits the phrase and passing witness together. A held trace can be reused on any new seed. | Matching an independent reading needs one coherence law, established for generated phrases, not assumed for all host functions. |
| Ranked obstruction | On the graph 0→1 and 2→3, exact injective integer ranks and local unit steps do not name state 2 from seed 0. A lower-rank predecessor at each nonseed repairs coverage. | Repair uses induction on natural rank and genuine linkage, not ranks alone. |
| Local multiplication | Repeating a passing block flattens exactly to multiplication of the labels. On any carrier with a deterministic step, the local product exists precisely for two seed-named inputs, and its output is independent of their labels even on a cyclic orbit. | Finite syntax/evidence recursion remains; no ambient induction or complete generation assumption is used. |

The parent [WitnessReuse](../BinaryFamily/WitnessReuse.lean) theorem checks a matching distinction without recursion: a Prop-only continuation is exactly equivalent to a Prop existence claim, while a data-producing continuation can be self-interpreted at the certificate type to return its witness. This need not assume equality of the original and reconstructed continuation.
