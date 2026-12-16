# The same e from area, compounding and factorials

`EulerFactorialAgreement0410.agrees` identifies the factorial-series Cauchy name with the exact reciprocal-area point e. The proof constructs finite Pascal rows, relates their entries to falling factorials, and gives the exact finite comparison 0 ≤ sum(k=0..n,1/k!) − (1+1/n)^n ≤ 3/n for n≥2. The independent compound-limit theorem then supplies equality. There is no interchange of infinite sums and no exponential ODE premise.

`EulerIrrational0410.irrational` proves this very point e is not any rational cut. For n≥2 its factorial series lies strictly between the degree-n sum and that sum plus 1/n!. A rational denominator divides n! once n is sufficiently large, making those two inequalities imply that an integer lies strictly between consecutive integers.

# Completed logarithm and exponential

`ActualLogDerivative0410` identifies the derivative of the actual anchored reciprocal integral at any positive completed point with the completed reciprocal. Secant endpoints and numerator reads may be independent, with either strict orientation; neither endpoint has to be the center. `AnchoredRateCongruence0410` provides the generic numerator-difference transport; `ReciprocalDerivativeMargin0410` derives a guard and precision for inverting positive completed slopes. `ExpNearZero0410` checks right secants of the actual exponential tend to one for positive rational heights via strict quadratic brackets. It is not yet arbitrary two-sided exponential differentiability.

The actual completed reciprocal and quotient operations now give log(1/X)=−log(X), log(X/Y)=log(X)−log(Y), exp(T−S)=exp(T)/exp(S), and exp(−T)=1/exp(T). `CompletedDifferenceFactors0410` also verifies the general factorization of semantic differences of independently completed products.

Kernel dependencies of the main results: propext and Quot.sound; no Classical.choice or sorryAx.

```
bd134a4bebcc6ecb58bced1f395384f76e24f57e7ac787c7d2db7581e91e2885  ProductReciprocal0405.lean
3a82dc46b7574744fe84d571076769228aae34a938c96e7a74b761fad7f04fdf  CompletedLogQuotient0410.lean
ceaf72fd3459c3825a432397a85db8e30cc8db8dc53996703fa1068f715f8040  ExponentialQuotient0410.lean
ec3f1472b3aa8135317b668d2f57f9b9d46f7abe9ead69dc2922ea4b63d87ecf  ExponentialNegation0410.lean
2a356ad094e4888617dbd731099ee42f435a8a4a690caa8f869e9f3ad7d4e5a0  AnchoredRateCongruence0410.lean
7f10d2a069d621840ad94ad569b09ce5638911dc836762f0f90a7480137f30b5  LogDerivative0410.lean
8dcd9bba6a185a1dbf534f9fcdfced707027e5e34d412d0b07b6e8dea19f72eb  ActualLogDerivative0410.lean
23690bee270c123521bba56732379931d851bf156a12b3e22543aa1e58aedf7a  ReciprocalDerivativeMargin0410.lean
e0da8194f72e5328b466d864ae35fa90083cf8399d64e3ffc608e93b0093c89e  ExpNearZero0410.lean
ead391a2ffdf734681997a22527aca167239bcb4c99cdc1973790b6a5925b2f9  CompletedDifferenceFactors0410.lean
82a7ea27e155cc32a531853d3a98ea883a2a038d7afc383798907c37feda802b  PascalHorner0405.lean
42271f36220693e11c9beeccce89e9ba6b5abaefd452b9735d448482d1881d56  CompoundingSlotError0410.lean
25c6eddb125a4f82124dda8338ebd7d4446c58f7b21cab4facab03f770450274  CompoundingSums0410.lean
c2ef2c47906e4dc99d1dcf3cf6cb8d6fea7fdd535a2cbaa461e8f44fd402900d  CompoundingAggregate0410.lean
40c0213cd45b4e35debfcfac80c293ce0a2e8a1fb78e4390dd7bd17e52ce24db  CompoundingBinomial0410.lean
b5dd2c17ecd257f72fb9f5b159f344b86e152c460f5312a8caf6ba7688e7718a  ConstantSequenceComparison0410.lean
fe1ba411db12ce9a419a7401ba16882287e7666a0e6859df160334ef37f02c22  EulerFactorialAgreement0410.lean
a295e68bab0b677f07c5e3574355f0308a0926f100d6f8a493442f4c733c1701  FactorialIrrational0410.lean
476de8640cd7c49ce52592f5ae3092a97d4673793f12fcb455b17f85e6f5fdc0  EulerIrrational0410.lean
```
