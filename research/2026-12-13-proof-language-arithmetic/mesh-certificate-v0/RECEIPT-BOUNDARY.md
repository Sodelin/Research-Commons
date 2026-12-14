# Calculus receipts without a global function

The preceding [ratio and local-modulus audit](RATIO-HULL-SIX-LANE.md) identified a gap: local accuracy at every rational sample does not force an interval-wide conclusion. This module changes what the finite checker receives. It has no primitive or parameter for a domain-wide function, derivative, or integral. It receives observed endpoint occurrences, a finite batch of local receipts, and the declared start/finish observations.

## What the checker proves

- An observation is a label paired with its value; labels aren't assumed to determine values. The Boolean matcher cancels **whole observations**, not just their labels, including repetitions. Its acceptance is equivalent to the exact multiset balance of the endpoints. Edges may arrive out of order and may form a graph rather than one linear chain. Multiple starts and finishes are permitted.
- Each row supplies a contribution and an independent signed residual band. The checker derives the exact equality of total row error and endpoint change minus the sum of contributions. Summing the local bands then gives a global two-sided certificate. All values must be in a common exact scale (for example, integer-cleared rational receipts).
- Reversing a row negates its contribution and swaps and negates the two error endpoints. The resulting boundary proof does not rely on the order in which the rows were generated.
- A stress fixture deliberately uses two different values under the same bare label and lists its edges out of order. The Boolean boundary check accepts it, and a separate theorem proves that no function from bare labels to values could encode the fixture. This is an arithmetic ledger proof, not a license to assign two different values to the same classical input in an analytic interpretation.

The main certificate proofs `exact_balance` and `tagged_receipt_without_function` contain no induction on mesh size: the endpoint matching provides cancellation directly, then a finite arithmetic law combines the residual columns. The generic matcher and finite sum lemmas **still use structural induction internally**. This removes the need for an ordered-partition induction in the calculus argument and removes the global function from the certificate interface; it does not claim an induction-free foundation or eliminate all mathematical objects.

## The discontinuity objection still applies

`equal_value_rows_block` proves a direct function-free obstruction: if every row has equal endpoint values, an unequal declared total endpoint value prevents any boundary certificate. The rational jump example can supply same-side rows with zero residual, but those rows alone can't produce the required boundary. Removing the function reveals the missing certificate rather than proving it away. A general real theorem still needs an independent argument that the needed receipts exist and fit across the cut.

## Verification

Stock Lean 4.19.0 (6caaee842e94), exit zero fe848c, standalone source SHA-256 `484dc4137e03a4fee6c8ca11ee10979ddca2aac2b15c3fc3fb14f7c8fc101b76`. The exact matcher reports [propext]; the main signed-band theorem reports [propext, Quot.sound]; the explicit no-function fixture needs no printed axioms. No sorry or Classical.choice. Next feed guarded quotient constructions into these local rows, then prove when a completed real interval can supply a coherent family of rows.
