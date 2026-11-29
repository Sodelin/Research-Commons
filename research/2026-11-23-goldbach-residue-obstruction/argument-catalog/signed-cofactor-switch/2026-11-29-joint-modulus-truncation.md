# Truncate the combined progression modulus in the signed cofactor switch

29 November 2026. Hand refinement of the [signed high-band switch](../signed-cofactor-switch/README.md) for each physical even target and a common prefix. It narrows a logarithmic cutoff loss in that proof, not the power scale of the central obstruction. No new Lean run or effective finite threshold.

Work on one modulus piece q∈[U,V], V≤2U, and switched cofactor α<k≤N/U. For the actual term keep the same Λ(N−kq), signed μ(k) log k and strict cutoff, and write the complete product μ²(q)1_((q,k)=1) as the sum of μ(d)μ(e) over d²|q and e|(q,k). Instead of truncating d and e separately, keep exactly the pairs whose `λ=lcm(d²,e)` is at most D. This truncation is independent of k and of the changing prime endpoint.

## Tail bound at the true modulus

The discarded incidence for a fixed d,e in the enclosing box is at most
`floor(2U/λ) floor(N/(Ue)) ≤ 2N/(λe)`.
The two arithmetic weights cost O((log N)²). Only squarefree e matters. Set g=gcd(d,e), v=e/g, so that g|rad(d), (v,d)=1, λ=d²v, and 1/(λe)=1/(d²gv²). Dropping coprimality restrictions for the upper bound, the coefficient tail is at most
$
\sum_{v\ge1}v^{-2}\sum_{d>\sqrt{D/v}} d^{-2}\sigma_{-1}(d),
\qquad \sigma_{-1}(d)=\sum_{g\mid d}1/g.
$
Here and below the mathematics in the displayed expression uses ordinary real inequalities, not a rounding convention for the original strict cutoff. For X≥1, expand d=gh in the inner tail. The resulting sum over g≤X costs O(X⁻¹Σ_g g⁻²), and g>X costs O(Σ_(g>X)g⁻³). Hence it is O(1/X); for X<1 the full series is bounded. Sum v≤D using D⁻¹/²Σ v⁻³/², and v>D using Σ v⁻². The result is O(D⁻¹/²). This coefficient majorant has the right tail exponent already at e=1; no claim that the actual signed progression saturates it. The discarded weighted actual sum is O(N(log N)²/√D), uniformly in the target, interval and prefix.

There are only O(D) retained pairs, since d≤√D, g|rad(d) and v≤D/d². Indeed Σ_d τ(d)/d² converges (it is ζ(2)²). The argument uses no distribution of the original k or q.

## What changes in the pointwise high band

Put L=log N, D=L^c, with a fixed c>2(A+4) for saving N/L^A. The proof's coprimality and exceptional prime-power arguments are unchanged on the retained pairs. In each retained pair, k↦kλ is still injective and both actual prime endpoints obey the same [maximal Bombieri–Vinogradov theorem](https://www.numdam.org/item/JTNB_2019__31_3_635_0.pdf), Theorem 1.1. Use saving exponent A+c+5 there, writing its permissible modulus limit as √N/L^b. Since k≤N/U and λ≤D, it suffices that

    U ≥ √N L^(b+c).

Thus, for the same numerical truncation D and the same B–V exponent b, the algebraic cutoff cost is one c, not three c; the retained roster also costs O(D) instead of the former crude D². The signed principal term for each retained pair is unchanged and obeys the earlier restricted Möbius and partial-summation argument; its logarithmic exponent can absorb O(D) pairs. The aggregate model itself is not altered. Dyadic partitions are paid from the fixed logarithmic slack. This is a comparison of sufficient parameter losses, not an optimized numerical boundary for B–V.

The hard remaining term still includes λ=1 and k comparable to √N. Ordinary B–V at √N divided by a log power does not control that component. No pointwise bound in the central band, finite cutoff or Goldbach claim follows. Source attribution and corrected strict endpoint are as in the original switch.

Finite replay (embedded below): 91,164 exact signed cofactor cells and 80 tail boxes. These verify the identities and signs, not the asymptotic theorems.

```python
from math import gcd,isqrt,lcm
from fractions import Fraction as F
from random import Random
from collections import Counter
import json
r=Random(2923);c=Counter()
def mu(n):
    x=n;s=1
    for f in range(2,isqrt(n)+1):
        if x%f==0:
            x//=f;s=-s
            if x%f==0:return 0
    return -s if x>1 else s
for _ in range(80):
    U,K,D=[r.randrange(5,45) for _ in range(3)]
    direct=0; censored=0
    for q in range(1,2*U+1):
        ds=[d for d in range(1,isqrt(q)+1) if q%(d*d)==0 and mu(d)]
        for k in range(1,K+1):
            ee=gcd(q,k)
            terms=[(d,e,mu(d)*mu(e)) for d in ds for e in range(1,ee+1) if ee%e==0 and mu(e)]
            assert sum(v for d,e,v in terms)==mu(q)**2*(ee==1)
            small=sum(v for d,e,v in terms if lcm(d*d,e)<=D)
            large=sum(v for d,e,v in terms if lcm(d*d,e)>D)
            assert small+large==mu(q)**2*(ee==1)
            direct+=abs(large)
            c['signed_cofactor_cells']+=1
    box=0
    for d in range(1,isqrt(2*U)+1):
        for e in range(1,min(2*U,K)+1):
            if not mu(d) or not mu(e):continue
            g=gcd(d,e);v=e//g
            lam=lcm(d*d,e)
            assert lam==d*d*v
            assert F(1,e*lam)==F(1,d*d*g*v*v)
            if lam>D:box+=(2*U//lam)*(K//e)
    assert direct<=box
    c['joint_tail_boxes']+=1
print(json.dumps(c,sort_keys=True))
```
