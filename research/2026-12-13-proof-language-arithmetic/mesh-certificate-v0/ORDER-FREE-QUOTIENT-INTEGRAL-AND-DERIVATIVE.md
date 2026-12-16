# Quotient integration without an endpoint-order certificate

On a guarded quotient chart, the completed integral can be constructed for every pair of centered endpoints without knowing which is larger or whether they agree. It is the completed name of the finite Taylor antiderivative increments. Uniform Cauchy control first compares **rational** endpoints, whose order is decidable. Cofinal common rational readings then transport the same estimate to arbitrary independent completed endpoints. This avoids a trichotomy axiom for completed reals.

- `OrderFreeValueIntegral0255.complete`: supplied and Cauchy for arbitrary endpoint pairs, with uniform approximation order; `agreesOriented` recovers the actual mesh construction when a comparison certificate is available.
- `OrderFreeValueCocycle0255.seam`: exact additive seams for all three endpoints without orientation certificates. `incrementIdentity` shows the anchored primitive's increments do not depend on the anchor.
- `OrderFreeValueFTC0255.signed` and `.atPoint`: two-point and fixed-point normalized limits of the order-free primitive give the completed quotient. Only metric apartness is required to define division; the sign is deduced. `OrderFreeDerivativeUnique0255.unique` proves uniqueness on a strictly nondegenerate chart and uses arbitrarily close rational probes, including at chart endpoints.
- `CompletedValueTransport0255.recode`: the already oriented value integral and its increments respect independent recodings of center and endpoints. Anchor recoding does not require the anchors to agree.
- `AffineBlockTransport0255`, `AffineBlockPullback0255`, and `AffineQuotientValues0255` add exact affine mesh transport and completed value/increment substitution. Mixed tags and zero-width leaves are retained. The positive affine push/pull cuts are uniform over translation for a fixed slope. These are ingredients, not yet a single completed integral substitution theorem with Jacobian scaling.

The chart and denominator guard remain hypotheses. This does not treat arbitrary functions or divide at zero width. Lean 4.19.0 replayed every source below with exit 0, without choice or `sorryAx`; final statements report `propext` and `Quot.sound`.

```
7139fdb64103b26033b498f800246d5e92fd7db6b1975236456e9bade3dbfb92  CompletedValueTransport0255.lean
ffbe30cf54e5ea9f19e23577ce2807ce9a956b18d56417d7a55addbe52022685  OrderFreeValueIntegral0255.lean
6de4eb195188d548c78cbff4e219fc32f208c13ba809bc768ad7f93706ab1994  OrderFreeValueCocycle0255.lean
ef47dae128240903bb099325faafdbf7654a689db3cb0a1f08e3e0cd2b25271d  CompletedSignedQuotientForward0255.lean
a4177b863b464068f108889188bb0d5dc17b1cd2ad35d179f1f6c33138b27be9  OrderFreeValueFTC0255.lean
d6d46f2bf5b5ea9796fefd2364ed9b5dac5e23634b155ffda638068b7818cbf2  SignedPointDerivativeUnique0255.lean
a7215440c2d7002f8048e32f90227e5a28d930d83422a3d7a639ca4f572b24f4  OrderFreeDerivativeUnique0255.lean
351e4dc042b6bc741b3af19d4b96a024ed0535d43518c2c4c2eb8fb3ac22c845  AffineBlockTransport0255.lean
64569828ee397cbe0b7e9c84704a7558e955d98f0d740fcd387c35ca2809231e  AffineBlockPullback0255.lean
7e99f562ee6403d1f41ab6c46dac5a9ce2c02c84e7c81843bae2607eb6bd0022  CompletedAffineEvaluate0255.lean
d6315b51853ed841847d6567df769d71903be07cdaf5da24f9f1c914aaa92c1d  AffineQuotientValues0255.lean
```
