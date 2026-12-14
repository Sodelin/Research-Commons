# Shared passing: accepted rules, retained meaning, and certificate cost

Lean 4.19 exact audit. The six standalone audit snapshots can be checked individually via `lake env lean shared-dag-six-pass/File.lean` from the parent package. [SharedPassing](../BinaryFamily/SharedPassing.lean), [GuardedEffect](../BinaryFamily/GuardedEffect.lean), and [ContextualMeaning](../BinaryFamily/ContextualMeaning.lean) are included in the joint package.

## What went through

- **Minimum within one rule set:** with a free unit, binary concatenation and free reuse, the fewest rows for m positive steps is its addition-chain length ℓ(m). Convert a chain to a graph by saving each sum. Conversely, retain the ancestors of the result, remove zero/no-op nodes, then take sorted distinct positive lengths. Every retained nonunit length is a sum of two smaller retained lengths, so this is a chain with at most as many rows. To expose both m and m+1, the larger endpoint cannot be an ancestor of the smaller; it costs at least one additional row, attained by appending the unit. Lean checks the consecutive-budget claim; the graph-to-chain equivalence is hand. Zero and one are free only if both corresponding leaves are part of the rules.
- **Topology vs inference:** the typed table validates backwards references and preserves the exact graph. A legal-reference graph still fails if the declared primitive claim is false. A parity example yields a typed certificate that 12 is even.
- **Erasing or moving rows:** a correct rekeying preserves observations; preserving legality alone is insufficient. There is a native stale-reference case changing 2 to 14, restored by correct rekeying.
- **Site context:** cache a proof of the action, not a terminal from another input, unless a relation between the sites is preserved or an adapter transports the result. Checked seed and interpreter counterexamples.
- **Forward and reverse:** early specialization of the Church table agrees pointwise with late specialization; typed Body receipts are recovered. Undo requires inverse primitive actions. The empty Body has no unary predecessor.
- **Exact divisibility summaries:** if additions can follow, residues modulo d are necessary and sufficient for testing eventual divisibility. For multiplication-only continuations, gcd(d,current) suffices and is minimal; for prime d this uses just two states. The gcd summary loses information once addition is admitted. This does not check signed order or compute quotients.

## Concrete behavior, not just counting

The least semantics for a requested observation is to identify two states if every permitted continuation gives the same observation on them. Lean checks that an abstraction respecting the observation and all continuations refines this equivalence, and that this equivalence itself is stable under composition of permitted continuations.

For resource scripts whose legal steps must never make stock negative, the exact pair is minimum initial stock and net change. To compose A then B, the needed initial stock is the larger of A's need and B's need minus A's net; net changes add. Lean checks the pair exactly predicts failure or the final stock at each input, and that no distinct pair predicts the same behavior at every input. The opposite orders of +3 and −5 have the same net −2, but need 2 vs 5 up front. This is not a model of arbitrary stateful programs or arbitrary observations.

## Benchmark and prior work

The row checker verifies the 128-round all-ones summary and its neighbor with 135 binary composition rows, versus 255 for the simple paired construction. It rejects a forward reference. An independent JS replay verified exact counts and parity for index values 1–512 (136,716 total rows); this is not a general runtime benchmark. The compiler emits only parent references, with no exponent or subtraction operation; Nat counts and JS exponents are reference checks. 135 is an upper bound, not a proved minimum. These row counts are not bit lengths of serialized references or a guarantee of cheap opaque action execution.

The construction matches the special-chain method in [Brauer's early paper](https://wwwhomes.uni-bielefeld.de/achim/Brauer_on_addition_chains_1939.pdf). Extending the bound to arbitrary shortest index chains is the [open Scholz–Brauer inequality](https://openproofnetwork.org/problems/scholz-conjecture/); this package does not solve it. General state transformers need not have a smaller exact representation. The target observations and permissible future compositions determine what may be discarded.
