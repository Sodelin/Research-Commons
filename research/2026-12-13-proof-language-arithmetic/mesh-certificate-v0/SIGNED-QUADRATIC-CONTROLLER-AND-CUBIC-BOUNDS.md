# Verified signed quadratic controller and cubic Bernstein bounds

Lean 4.19.0 independently replayed all four files below with exit 0.

- The executable quadratic controller normalizes the common denominator stock without changing exact verifier coefficients, tests either sign on any strictly ordered rational window, and returns the original quotient ordinary FTC theorem for any polynomial numerator whenever certified. For interval endpoints coding the same rational, the point path returns an exact denominator zero or an accepted original one-leaf guard with FTC. A bounded miss or an unsupported coefficient-list shape is explicitly unclassified; the alternate entry point then invokes the previous exact-root/bracket/guard fallback. Fixtures returned the positive, negative, unclassified, point-zero, point-guard and fallback states. The fallback execution returned 1/4.
- The reciprocal budget is computed rather than chosen by the caller. The integer ceiling is least for the stated certificate inequality, not necessarily the least possible budget over all proof methods. Both ceiling and bounded Boolean checking are unchanged by joint positive scaling of the appropriate stocks. The fractional alias fixture gives different answers when a reserve is left unadjusted and identical answers when it is rescaled.
- The cubic layer now has exact midpoint transforms and a sound bounded recursive certificate for all cubic control triples. The off-center positive cubic product missed at depth one and certified its lower bound at depth two. This is a checked cubic control theorem with a specific exact product interpretation, not yet a raw arbitrary cubic quotient controller.

The named main proofs report propext and/or Quot.sound, without Classical.choice or sorryAx. No claim covers arbitrary-degree adaptive checking, fixed-depth completeness, or an unrestricted FTC.

- `BernsteinCubic2025.lean` SHA-256 `e2d193ab2e2d9dd0dfb13e61188ceacb8f76a88c0efd5bacec4c8837e1cdbdc8`
- `BernsteinCeil2025.lean` SHA-256 `353635acf00bc375083f7da450aa119f22143913a8400323ee651c3fdb91b2a0`
- `BernsteinScaleAudit2025.lean` SHA-256 `0e34e133ff4e6244bcaf3ad69f3147d0cbe7d0a6db086f7d42ada823f1c0887b`
- `SignedQuadraticRunner2025.lean` SHA-256 `e159db2adca60e844be17bc5951d2c70cbc77276c5624c44d3b49d3258fb528e`
