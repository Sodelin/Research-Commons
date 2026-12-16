# Deriving logarithmic additivity from reciprocal meshes

**Construction.** On any strictly positive rational interval the literal reciprocal graph (y=1/x) supplies arbitrary ordinary tagged meshes, and its readings are Cauchy. The left endpoint derives the separation from the pole; no sampler or logarithm is assumed. `ReciprocalIntegrable0335.integrable` packages this as ordinary integrability. `LogPositivity0335.bounds` bounds all readings by the exact rectangles (b−a)/b and (b−a)/a. Its cocycle glues adjacent intervals without matching their meshes.

**Multiplication law.** Multiply positions and widths by the same positive rational c. The reciprocal height changes by 1/c, so each weighted mesh reading is preserved exactly. `ReciprocalScale0335` checks push/pull, cofinal mixed reads, and the induced equality on independently named endpoints without supplying an orientation. `LogMultiplication0335.fromOne` proves log(xy)=log(x)+log(y) for rational x,y>1, defining log as the integral from 1; this equation is not an axiom. `LogScaledCocycle0335.scaled` verifies the more general orientation-free seam on any positive common chart containing the original and affine image charts. Its endpoint scale is rational; arbitrary completed scale operands are not claimed here.

**Toward Euler's number.** `LogHeightBracket0335.unitBracket` proves the strict rational bracket log(3/2)<1<log(8) using the mesh bounds. Existence and uniqueness of the completed input at height 1 are separate next obligations, not asserted by the bracket.

**Additional rational chart check.** `RationalCrossNumerator0335` derives a signed derivative margin m/D² from a signed cross-numerator bound m for P'Q−PQ', a bound D for |Q| (obtainable from the finite chart), and a denominator-away guard. The earlier derivative-to-secant result converts this to a signed all-pairs guard. No monotonicity premise is used.

The abstract cocycle-to-multiplication transfer is axiom-free in Lean. Concrete integrability and transport use `propext` and `Quot.sound`, not Choice or `sorryAx`.

```
e74e6c34a6377fca9492d3f8f16f208da87233bce59a3679d6de1bb3babf195b  ReciprocalIntegrable0335.lean
2f5a24164b7a2d61e760d9d5c8e75a8002381ae1403654ec15918bb993824884  ReciprocalScale0335.lean
2aad427624b81dcdf12f73c7a20cf031e05e507015b6c243586aa3b3471aaad5  IntegralCocycleLog0335.lean
898f8ae019775c105d6f62400004156567bbc141f9872f01abbde4959adbbc53  LogPositivity0335.lean
54401373ff1bcb4fa4f839d2d64afac4f268f9245cc53007de5ce6f3e5b70edc  LogMultiplication0335.lean
d77aeb0e0b65ca135c428de844fec32c6cd9c0aa027675c7542c17d84525aff9  LogScaledCocycle0335.lean
9c5de38737181d8323b145c873fb1f6c157cfb532f4e27eb6c2bb8543024461f  LogHeightBracket0335.lean
4f9fe0fb82e5b12ccdacfc9c281bcdd5398bffc79c3ca7910c96fd46bec5189e  RationalCrossNumerator0335.lean
```
