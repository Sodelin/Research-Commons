# Ordinary anchored ODE and exact observable compression

Lean 4.19.0. Three core lanes and root replay. No proof holes.

- `ScalarODEComplete0450`, `ScalarODEFlowSimplify0450`, `ScalarODEInitialExists0450`: within completed uniform differentiation on each bounded chart, arbitrary completed coefficient K, starting point X, and initial value V admit a unique solution y′=Ky. The flow is F(Y)=exp(K·(Y−X))·F(X). The bound and continuity of F come from the equation itself (`ScalarODEStock0450`). K does not need a sign decision; no Choice.
- `PointLocalRealConstant0450.constantOn`: a point-local two-moving-endpoint zero derivative gives equality at arbitrary completed endpoints when the stated bisection bar is supplied. No uniform radius, value bound, or Choice in this theorem.
- `AnchoredFlat0450`, `AnchoredRealConstant0450`, `AnchoredProduct0450`, `AnchoredODEUniqueness0450.uniqueWithBar`: the ordinary one-moving-endpoint y′=y plus y(0)=1 yields the actual y(T)=exp(T) on a nondegenerate bounded chart containing 0 and T. The proof derives local product and zero-derivative facts, cuts the chart into a finite collection with point-specific radii, and extends rational equality to the completed endpoints. The uniform-derivative assumption is removed rather than inferred. The chart bisection bar is explicit, and the tag-position split in this version uses Classical.choice. Local product and continuity sublemmas do not use Choice. This is the pointwise theorem for coefficient one; the arbitrary-coefficient theorem above retains chartwise uniform differentiation.
- `ObservableCompression0450`: separate forward recording and backward recovery as evidence rules. A property descends exactly to smaller descriptions precisely when every pair of whole states sharing a description agrees on that property. A concrete collision forbids descent. Exactness for every property forces the reports not to merge distinct wholes. A two-switch agreement property is not captured by either marginal, but is captured jointly. No numeric domain, weights, representative selection, or extra logical axioms in these declarations.

Replay SHA-256:
```
49b68493a3b9b37f8313d3aeae2d94ee065059c2138331dc198780f13d15988d  ScalarODEStock0450.lean
1d0a3aa3d90c8a0e90032d89ff5a5feef0486ba61bf904e48d2cb1b57976dd7e  ScalarODEUniqueness0450.lean
4b26637e8d5d7acd96748bd2e45ac6d0f56e3cbb0406b1f9752c3d9499c9e277  ScalarODEComplete0450.lean
64865d203d3a27e60e2c3caaf1cdf7a78882ec9aec756d0797018029540333d6  ScalarODEFlowSimplify0450.lean
85eebf662de716cda2fba7ec517836b73d4310dfd73450d41ce9d08c3caede0d  ScalarODEInitialExists0450.lean
7daff48e4bfb74d1e9b4976a2d354b7cef0387824d26f97e006b0e005df55764  PointLocalRealConstant0450.lean
e7d208be2a4695ba16febc6f7868919018490df29d0869f8104d88d7b8c354eb  AnchoredFlat0450.lean
b8850025d2a90d05413b0072ff1e1c3c72a11251def5889f7aad1954e2aab900  AnchoredRealConstant0450.lean
7ae844a91d197534dac469ee2f61b4736d844120800a2a490814ef79ac0d7444  AnchoredProduct0450.lean
4986b70e11d4aba72e6db8d4c37ac73e97659a578285a344ebbfb594608b7366  AnchoredODEUniqueness0450.lean
1036baae122eec69f67fe5429a3df8e55a15d3693aa86b04c8d1049ee2161888  ObservableCompression0450.lean
```
