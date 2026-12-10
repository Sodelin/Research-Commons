# Verification and scope

## Kernel outputs

Run `lean UniformRayCore.lean` and `lean HeptagonMomentWitness.lean` under Lean 4.19.0 commit 6caaee842e94. [The checked receipt](LEAN.txt) records affine numerator normalization, integer sign and modular atom stabilization, Boolean period, attainment and unchanged-error drift, and construction and exact modular elimination pivots for one strict heptagon. No `sorryAx` or native axiom appears. The application of the uniform-ray lemma, the calculus and generic inverse, and the weighted geometric proofs are not fully formalized.

## Reproducible checks

From this directory:

- `python3 verify-heptagon-degree-four.py`: exact two heptagon determinants and independent symbolic facet and fan differentiation; 392 entries agree. `g++ -O2 -std=c++17 minimal-degree-range.cpp -o /tmp/minimal-degree-range && /tmp/minimal-degree-range`: exact prime-field full-column ranks for 60 strict shapes, one for each N=5…64. Denominators and the sign test are verified before using the modular conclusion.
- `node cycles/verify.js`: exact bounded graph and fan checks and replay of 125 literal geometries. This validates graph hypotheses and the bound arithmetic, not observed stabilization out to the stated onset or period.
- `python3 verify-period-floors.py diameter6-certificate.json`: download the fixed earlier public certificate and verify its SHA as described in [the period limits](Uniform-Ray-Limits.md). This replay is arithmetic applied to the prior exact fan and portal formulas.
- `python3 -B verify-balanced-two-two.py` (SymPy): enumerates the weighted two-2:2 branch and checks generic and exact algebraic exceptional cases, including both hull orientations. `python3 -B audit-balanced-two-two.py`: separately reproduces the exact 78 labeled positive-balance topologies and independently checks both hull orientations at the 28 strict rational one-dimensional exceptions. The 3:3, alternating, and larger-fiber arguments are hand proofs.

[Exact run receipt](REPLAY.txt).

