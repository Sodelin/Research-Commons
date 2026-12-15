# All-degree Bernstein subdivision and signed polynomial controller

Lean 4.19.0 independently replayed all files below with exit 0.

- The Pascal control evaluator now has exact left and right midpoint subdivisions at every degree. A recursive bounded execution proves the claimed lower and upper values throughout the represented window whenever it accepts, not simply at sampled points. The degree-four control fixture failed at depth one and passed at depth two. This is a theorem about correctly supplied Bernstein controls, not yet a universal converter from raw power coefficients.
- One typed executable controller handles signed raw cubic and quadratic rows on arbitrary ordered rational windows. It normalizes signed common stock, handles alias endpoints separately, and returns an original quotient FTC theorem on an accepted sign check. On a bounded miss or unsupported coefficient-list shape it remains unclassified or uses the explicitly requested fallback. The regressions actually executed positive and negative cubic, depth-eight miss, quadratic, point-guard, and exact root at 1/4 through fallback.
- A generic one-branch quotient FTC theorem uses an exact rational alias and an oriented margin, with normalization and reflection as reusable corollaries. It does not require a second independent reserve premise. A valid away margin precludes an exact denominator zero.
- Independently, the raw quartic [16,-56,132,-152,76] was shown pointwise equivalent to controls [16,2,10,2,16] on [0,1] and bounded by 2 and 16 there. This is a different fixture from the adaptive quartic; the upper bound fails at x=2. Raw all-degree conversion, if sought, still needs a general theorem.

Main declarations report at most propext and Quot.sound, with no sorryAx or Classical.choice. No uniform depth, runtime, or unrestricted FTC is claimed.

- `SignedPolyRunner2040.lean` SHA-256 `169efb548112e7383bce0621b5ae2992b607fa0977154aa7cdb57b3d2027a7fc`
- `RawMarginFTC2040.lean` SHA-256 `82c43e841957d4eeb7b5b4f1b497def62d7b2b823432c9b014451d915c578599`
- `QuarticControlAudit2040.lean` SHA-256 `b1c0dd838925af2628405d74eb21c43f8a9f440d3a6fe9174587daa9c8c435e2`
- `BernsteinSplitGeneric2040.lean` SHA-256 `7ad1f590e0989bd996150a21bb2eb041faca37b36520309b601a20862acfd2d8`
- `BernsteinRecursiveGeneric2040.lean` SHA-256 `bb8dd9a8f31c08b7145ee642a7a841a2b6b7243ee3e7d21a9797e5fb37df5de4`
