# All-degree raw Bernstein conversion and ordinary quotient FTC

Lean 4.19.0 independently replayed all six exact files below with exit 0.

- The missing raw conversion is now checked for every finite integer coefficient list. A Pascal control shift implements multiplication by the homogeneous right coordinate, scaled by the new degree. Combining this with the constant-control sum gives executable Horner-to-Bernstein conversion. The verified stock is positive; the simple compiler uses one degree step per coefficient and introduces factorial-scale integers. It is exact but not optimized or a minimum-degree representation.
- On [0,1], the resulting controls denote exactly the original raw denominator at every represented rational point. A successful bounded two-sided adaptive check plus the requested reciprocal margin transfers to the ordinary FTC of the original polynomial quotient, for either orientation and arbitrary polynomial numerators, with positive common coefficient stock. This generic raw-to-FTC interface is conditional on acceptance, not a promise of bounded success for every root-free polynomial.
- The raw nonzero-degree-four fixture passed at depth two after failing at depth one; the quotient theorem was checked at a sufficient depth. A separate explicitly paired alias also certifies this genuine quartic using degree-four controls.
- The audit corrects an earlier fixture label: the adaptive controls in BernsteinRecursiveGeneric2040 are not simply degree elevation of the off-center quadratic. The middle control is four units higher, giving the actual extra quartic term. This numerical fixture remains sound; the exact audit both describes the extra term and rules out reserve 7 at every depth at the original stock. The separate raw quartic pairing in this checkpoint adjusts the last control by another six units, with its own exact raw identity.

Main theorems report propext and/or Quot.sound without Classical.choice or sorryAx. Arbitrary rational-window raw conversion, stock minimization, unrestricted FTC and uniform complexity are not asserted by this checkpoint.

- `AdaptiveBernsteinAlias2045.lean` SHA-256 `0aeffc344d2f83ecdbcc640d748b1fb61faa99353f1e86d4a338c24647a84e9d`
- `BernsteinTimesRight2045.lean` SHA-256 `98084469a77b981d904d3861bfb9f725de6a4eaed9f64ddc47f082091943f221`
- `BernsteinElevate2045.lean` SHA-256 `dd3658c0fe6423eefcdb0c5fabdab9e8412b5a9ccb30c741d802e18668e4f63e`
- `ElevatedQuarticAudit2045.lean` SHA-256 `e80657d1253b9a63889ebabccba4c4ca2778ca1e7b91218f1778b852c83a4e07`
- `BernsteinRawCompile2045.lean` SHA-256 `dd5b53e41e29601f7263ee9d04405aced05785cdcc011189da1f749c9dbc5ed6`
- `CompiledBernsteinFTC2045.lean` SHA-256 `483b52068871ca54d4ba419111fa946e8749ab481935cec1dbf1447e720846cb`
