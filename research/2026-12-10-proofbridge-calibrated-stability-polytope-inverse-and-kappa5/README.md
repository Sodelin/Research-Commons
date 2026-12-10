# ProofBridge: calibrated noise, polynomial inverse tests, and winding five

## Geometry and inverse tests

- [Square two-ray cube-root estimate](square-cuberoot.md), [four-vertex and area-free alternatives](square-noisy-dichotomy.md), and [compressed square/triangle tests](compressed-two-ray-stability.md). These are the calibrated actual side-ray or apex-ray menus. The general square noise estimate is pointwise cube root near the square or with a fixed positive area floor; when area may vanish, the global alternative explicitly includes square-root distance to a diagonal segment. At most four vertices gives the sharper square-root near-reference rate. Triangle noise similarly has a reference-or-segment alternative, not an unconditional true-shape modulus. No pairwise Lipschitz claim.
- [Continuous gauge inverse](continuous-gauge-inverse.md): three continuous expectations identify any fixed planar convex body, no cap or area floor, with a pointwise cube-root modulus. The gauge is **not generally polynomial**; polygon sharpness uses an additional vertex. Two continuous expectations cannot identify a fixed target in the unrestricted class.
- [Polynomial inverse at a polygon's own vertex cap](capped-polynomial-inverse.md): three calibrated polynomial expectations suffice (minimal for N≥4, with a separate two-summary triangle construction). Sharp pointwise square-root stability. [No-cap polynomial inverse](polynomial-no-cap.md) uses three polynomial expectations for a fixed polygon among all convex bodies, with a sharp pointwise fifth-root bound for that score; not a lower bound on all polynomial menus.
- [Higher-dimensional polynomial polytope identification](polytope-summary-count.md): dimension d requires d+1 continuous expectations for exact identification in the full-dimensional no-cap convex class, and polytopes admit an explicit polynomial menu at that count. No higher-dimensional stability exponent.
- [Generic fixed two-ray recovery](generic-two-rays.md): for any fixed distinct projective directions, generic strict N≥4 polygons are globally identified by normalized moments through 2N−3, with local pairwise and global-small-residual pointwise Lipschitz stability. This does not include symmetric regular targets or settle the generic minimum degree.

## Cycles and Gardner

- [Exact adjacent winding-five minimum](kappa5-exact.md): (N(a,5)=5(a+1)+6) for all (age5). The [explicit two-winding return](two-winding-return.md) gives a general constructive upper, not a matching asymptotic slope as winding grows.
- [Weighted Gardner 5555 branch ledger](weighted-5555-index.md): zero discrepancy under separated fixed Gardner, size two without hull on fixed Gardner, and sizes five/six without hull for all distinct four-direction menus. Sizes three and four are not resolved in this packet; no general measurable result.

[Replay commands](REPLAY.md) separate exact incidence and cycle programs from the Lean arithmetic lemma. The analytic geometry, topological lower bounds and finite enumeration completeness are not claimed fully Lean-formalized.
