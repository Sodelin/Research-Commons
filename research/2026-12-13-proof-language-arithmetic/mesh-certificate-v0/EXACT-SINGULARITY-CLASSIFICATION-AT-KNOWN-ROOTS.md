# Exact singularity classification at known polynomial roots

The previous checkpoint required a supplied test saying whether the reduced denominator vanishes or is quantitatively apart from zero at the center. That test is now **derived** at any known completed root of a nonzero original denominator, with no supplied root classification, squarefree basis, local guard, or sampling sequence.

- `OriginalRootReduction2340.resolved` computes the squarefree basis and gcd and proves the two branches. A retained zero forces the original defined rational readings beyond every magnitude bound. A removable zero gives a guarded local rational window and agreement with the reduced quotient on that window.
- `KnownDenominatorSingularity2340.completedExactlyRemovable` and `cauchyExactlyRemovable` give exact equivalences for the original punctured readings on every positive-width rational window, including centered roots on the boundary.
- The underlying result applies to any rational polynomial read at a known completed root of any nonzero rational polynomial. Two independent constructions were checked: cut the squarefree polynomial by its gcd with the target, or isolate the joint roots using the product and classify the target inside an isolated window. The product route also produces a zero, quantitatively positive, or quantitatively negative tail judgment. No claim about comparative speed.
- A rational-representative regression derives both branches for `(x−1)/((x−1)(x−2))` on [0,3] from readouts, without a supplied local margin. The theorem does not decide arbitrary real equality, only reads at a center carrying a polynomial-root proof; it does not make the original quotient defined at the canceled zero.

Lean 4.19.0 (6caaee842e94), all four sources replayed with exit 0. Main declarations depend on `[propext, Quot.sound]`; the basis computation uses no axioms. No classical choice, sorry, or native-decision axioms.

```text
19681d61c4877025bfdb864d92a17a6994c5bc5c058b4ee4c96ba6a3467238c6  OriginalRootReduction2340.lean
7ba545b6f859d92f5ad1e3b3500c27c3998f696e44be927c83805072a148be84  AlgebraicNameRead2340.lean
8e3237665f82aa0c281ac2373646a64e3392371142d3e26e4fb887fe5b840dc9  KnownDenominatorSingularity2340.lean
11e724790a65bf6fe291e35109795433735ad85be468150b6b2afc5891861da2  RepresentativeReceipt2340.lean
```
