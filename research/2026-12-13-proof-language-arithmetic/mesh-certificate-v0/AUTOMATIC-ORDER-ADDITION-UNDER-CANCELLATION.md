# Exact order addition under cancellation

At every certified completed root of a nonzero original rational polynomial denominator, the actual computed gcd cancellation satisfies

```text
original derivative order = common factor order + residual denominator order.
```

Unlike the preceding conditional theorem, `ComputedCancellationOrders2355.actual` constructs the needed common squarefree carrier and local factor forms rather than requiring the caller to provide them. It includes both factors vanishing, only the common factor vanishing, and only the residual denominator vanishing. The orders are intrinsic and unique, with order zero meaning the polynomial does not vanish. The comparison starts from a known denominator root, not from an arbitrary unclassified completed real.

`AlgebraicOrderAvailability2355.subtractOrder` gives the literal subtraction formula. It derives that the common order cannot exceed the original order, and verifies that precisely canceling all the original order gives a finite punctured limit on a positive-width window. Strictly positive residual order gives magnitude divergence. The proof neither changes the original expression's domain nor supplies an asymptotic rate.

The irrational regression uses the actual reduction of `h/h³` for `h=x²−2` at its positive root. Lean checks orders 3, 1, and 2 and proves that the named root cannot agree with any rational constant. The same residual order is the computed catalog label.

Lean 4.19.0 (6caaee842e94). All four source files replayed exit 0. Main declarations use `[propext, Quot.sound]`; no classical choice, sorry or native-decision axiom.

```text
45cb76b9311b32806ee25880addbc99d424393aa26ca810d439fb9ac448d1e6e  SharedCarrier2355.lean
26eb389d776eeb9d586afca764a71db3c57dc5f0071000383c7ebe6c59269ff7  ComputedCancellationOrders2355.lean
424fa3425a5bef77ce1ca415c69dfe5f92766e8b12078a3d9b3897f98255de8a  AlgebraicOrderAvailability2355.lean
052c0d0a4e18f2ded54e3cef39697b405d35435a7271bd40fef49dffebe9adfe  IrrationalCancellationOrder2355.lean
```
