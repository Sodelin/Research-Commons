# Exact pole and removable-hole catalogs

For two finite rational coefficient rows and any nonempty closed rational interval, `ComputedSingularityCatalog2345.total` detects an identically zero denominator or compiles two exact finite root panels, one for genuine poles and one for removable holes. A squarefree gcd split produces the two live, squarefree, coprime rows. It is not necessary to supply a list of roots, exclusions, or sample points to the compiler.

- Every original denominator root has a class in one panel. Classes cannot repeat within a panel or appear in both panels, even under differently encoded names. The rational bounds of differently tagged windows need not themselves be disjoint.
- `additiveCount` proves that the two computed counts add to the exact count of any complete original denominator panel. A separate generic theorem verifies count invariance for complete panels and additivity for disjoint, exhaustive subpanels defined by different polynomials.
- On a positive-width window every pole represents divergence of the defined original quotient, and every hole represents a finite punctured completion. A zero pole count is equivalent to admitting a guard on the whole reduced denominator, which supplies the validated fundamental theorem of calculus for the derivative of the reduced quotient. This does not assert the uncanceled expression was defined at a hole, or assert improper integration at a pole.
- Singleton windows give exact algebraic inventories only, not punctured-limit claims within a one-point domain.

For `(x−1)/((x−1)(x−2))`, the compiler returns (poles, holes) = (1,1) on [0,3] and [1,2], (0,1) at singleton 1, and (1,0) at singleton 2. The separate core arithmetic regressions also verify counts on [0,1] and [2,3]. These tests are checks, not the source of totality.

Lean 4.19.0, x86-64, commit 6caaee842e94. Main declarations use `[propext, Quot.sound]`; no classical choice, sorry or native-decision axioms. Source checksums:

```text
fab8108a078f4b6740f8442a1d3ef0da8e3a16df8b7855fecf80bceac8e02ac7  SingularitySupportCatalog2345.lean
cb80dc517b9ee96f449d2e2cb8beaa2f9694e0d70beaeba1e2e6936b473ceba5  SingularityPanelAdapter2345.lean
8bb011023e3d88dbb42b5e2e8af8e48cd52f6a2e9c3c181d162e8d8a72d91a40  PanelStockInvariant2345.lean
c6dcade851b19bd5581233e8d5fbdf22ff0e37af572f19fd698abf1666eaeec4  ComputedSingularityCatalog2345.lean
27399969473bc2df97c76281ba420f694fdfb9123c412904fc5c421844f8d6e1  ComputedSingularityExamples2345.lean
9c71b3a3f3fea003056f2331e5e489f209a7c7aa90809af3af422c454ec15414  QuotientCatalogFixture2345.lean
```
