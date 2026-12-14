# Rapid generalization pass: six common laws

All six results here are hand-level statements with explicit scope, not new compilation receipts. This extends the [whole-family audit](GENERALITY-AUDIT.md).

## One: replace equal readings with equality under every permitted continuation

Read a state now and again after every admissible one-hole context, including the empty context. Two presentations may be substituted exactly when no such experiment distinguishes them. This is the largest congruence preserving the readings: substitutions persist after another context by composing contexts, and any congruence preserving the readings passes all context tests. Replace repeated occurrences one at a time. For partial actions, include refusal among the outcomes rather than ignoring failed experiments. If costs matter, record them in the readings.

The smallest deterministic counterexample to using only the present read has three states: two look dark now; one remains dark after a tick, and the other turns bright. With only two states a nontrivial present collision forces the observation to be constant. This gives one law for body reuse, clock observers, and arithmetic encodings. It does not construct a free copy of a linear resource.

## Two: range certificates glue on intersected cells, not just on a line

Overlay any finite collection of partitions into their nonempty joint cells, with nonnegative additive masses. For each joint cell take the greatest inherited lower bound and the least inherited upper bound. If those bounds conflict, no pointwise assignment exists on that cell, even when its mass vanishes. Otherwise the joined lower and upper totals are sharp from this data alone: taking the corresponding endpoint as a constant on each joint cell attains the bound. Extra properties on the underlying function could narrow the range further.

The joint masses cannot in general be replaced by marginals. Give two row cells and two column cells equal marginal mass. Put the low range on the first row and first column and the high range on the second row and second column, with the two ranges touching at their middle value. Off-diagonal overlaps are pinned to that value. Changing how much mass lies on the diagonal changes the output enclosure without changing any marginal. Indeed one can recover any chosen intersection mass from the general enclosure engine by permitting unit height only on the chosen cell from each of the two partitions and zero elsewhere. This covers tagged intervals and finite rectangular meshes. Infinite convergence remains a separate width or completion statement.

## Three: finding a matching receipt does not transport its conclusion

Given a finite roster, decidable matching readings, and proof that every queried reading appears in the roster, a first-hit scan yields a matching row. To interpret its witness at the requested target, additionally supply transport between the relevant witness types. Replaying the row also needs an endpoint reflection rule if one wishes to recover the target state itself. This separates proofs of search coverage, witness transport, and replay. For a counterexample, let two states share a reading but let only one admit a witness. The one-row roster covers the readings, but no rule can turn its witness into a witness for the other state. This applies to division rows, certificate reuse, and safe-cell lookup.

## Four: aliased states can retain a divisor without retaining primality

On a deterministic passing orbit, fix a positive divisor. Divisibility by it descends to states exactly when each collision gap is a multiple of that divisor. The forward implication is the useful part: pass any collision forward just far enough to land the earlier count on a multiple. The two new counts still collide, so the later one must be a multiple too. The same condition makes the whole remainder descend, not merely the yes-or-no divisibility test.

Literal primality cannot survive even one collision. The collision makes the subsequent orbit periodic. Choose a sufficiently late prime and pass forward by enough whole periods to reach a composite multiple of that prime in the same state. This requires the ordinary theorem that primes are unbounded. The distinction is why a finite modular clock can recover a remainder while failing to recognize all primes. Recovering the unrestricted quotient for a fixed divisor together with the remainder would recover the original count, so both cannot survive aliases.

## Five: a checked candidate is not a witness that will compose

An ordered, unbounded scan of candidates needs a proved hit. With a decidable test and proof that some candidate passes at a finite index, the tail-recursive search that advances after each failed test can be justified by accessibility: any successful index bounds the number of failed advances before a hit. This makes the least successful index available without a choice of an arbitrary witness. It is not a termination argument if the only input is that all checked rows are sound.

Nor can a scan stop at the first locally acceptable intermediate state unless that state extends to a full receipt. For one input, suppose both a dead-end intermediate and a live intermediate pass the first test, in that order. Suppose the second test accepts only the live intermediate. The joined relation has a witness, but greedy local selection fails. The remedy is to scan using extendability or prove that the first local choice never destroys it. For finite trees, the following law supplies an exact extendability test.
## Six: glue local witnesses without using equality of their internal proofs

Let the parts form a finite tree. Each part lists the interface fields it can see and supplies a finite list of admissible local receipts, each with a value for those fields. Require the parts that mention any one field to form a connected subtree. Two neighboring receipts agree when their readings of every shared field match. The internal derivations do not need to match.

Process the leaves first. Keep a receipt at a parent exactly when each child has at least one surviving receipt that agrees with it along the edge. Save one such child receipt per edge. A global compatible selection exists exactly when the root has a surviving receipt. Necessity is by restricting a global selection. For sufficiency, start at any surviving root receipt and follow its saved child pointers. Any field mentioned at two selected parts is mentioned all along their connecting path, so the reading passes unchanged by the edge matches. The selected local derivations now agree on all shared fields. This is a finite construction using inspection of the supplied lists, not a rule that produces those lists from an arbitrary problem.

A cycle can defeat pairwise checks: let three Boolean fields travel around a triangle. Each edge lists the two assignments in which its endpoints differ. Each shared field can be matched between every pair of adjacent receipts, even after repeated pruning; no three field values can satisfy all three edges together. The tree and connected-field premises do real work. A cyclic interaction can be restored to the theorem only by using larger interfaces or otherwise proving that the hidden compatibility is retained.

A linear certificate assembled from adjacent interface states is the path case. A shared witness tree is the branching case. A finite search or an all-cutoff number-theory claim does not become covered unless the listed receipts themselves are complete where completeness is required.

## Takeaway

Do not unify by calling every object a certificate. Unify by proving when a local reading survives a continuation, when witnesses move across an interface, and when the resulting local receipts can all be realized together. The finite tree theorem is a candidate common implementation. Its triangle counterexample is an explicit regression test. Proving coverage of a generated roster at every required precision or cutoff stays outside the theorem.
