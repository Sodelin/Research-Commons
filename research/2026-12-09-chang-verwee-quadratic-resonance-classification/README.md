# Classifying resonant prime endings in two quadratic unit systems

Nolan Downard / Research Commons. Hand proof and exact quadratic-arithmetic interval check, not a priority claim or Lean certificate.

For any two fixed quadratic unit recurrences \(P_i(x)=x^2-a_i x-1\) with \(a_i\ge1\), use their complete canonical terminal words. There is a precise dichotomy:

1. If their quadratic fields differ, every fixed two-system ending pair has limiting frequency equal to the product of its two marginal frequencies.
2. If their quadratic fields coincide, pair frequencies are lengths of an explicit intersection on a one-dimensional circle. Some fixed pairs always fail the product law, but the possible bias can be bounded uniformly. Both statements also hold among primes in each fixed reduced arithmetic progression and among the integers.

## Derivation

The [quadratic interval detector](../2026-12-09-chang-verwee-six-way-audit/README.md#2-actual-p1-advance-all-fixed-quadratic-pisot-units-in-the-companion-family) gives an arc \(I\) for each complete terminal word, used at phase \(n\alpha_i\pmod 1\), where \(\alpha_i\) is the contracting root. Arc length is the marginal. The detector also shows that no nonnegative integer orbit hits any exact finite endpoint.

If the fields differ, their intersection is \(\mathbb Q\), so \(1,\alpha_1,\alpha_2\) are rationally independent. Weyl's criterion on integers, or together with Vinogradov on primes, gives product Haar measure. A fixed arithmetic class uses the same irrational phases up to a multiplier on integers or rational shifts on primes.

For the same quadratic field use an integral basis \(1,\omega\) of its ring of integers. The roots are algebraic integers, so \(\alpha_1=u_1+k_1\omega\) and \(\alpha_2=u_2+k_2\omega\) with nonzero integers \(k_1,k_2\). Let \(g=\gcd(|k_1|,|k_2|)\), \(A=k_1/g,\ B=k_2/g\). The exact joint frequency for arcs \(I,J\) is
\[
\mu_{A,B}(I,J)=\lambda\{t\in\mathbb R/\mathbb Z:At\in I,\ Bt\in J\}.
\]
The circle variable \(t=n g\omega\) is equidistributed for the same types of samples. The formula is computable by a finite interval intersection or exactly in the quadratic field.

There must be some pair of complete cylinders with nonproduct frequencies: the graph image \(t\mapsto(At,Bt)\) is closed and proper, so its open complement contains an open rectangle; choose sufficiently deep nonempty complete cylinders inside that rectangle, using the interval partition and the uniform decay of cylinder lengths at increasing block depth. They each have positive marginal and the joint event is impossible.

For a quantitative check, condition on \(x=At\). The \(|A|\) equally weighted lifts map under \(B\) to a translate of equally spaced points with spacing \(1/|A|\), because \(A,B\) are coprime. A single arc \(J\) contains either the floor or ceiling of \(|A||J|\) of those points (endpoints do not affect the integral). Integrating over \(x\in I\) and repeating with the coordinates interchanged gives
\[
\left|\mu_{A,B}(I,J)-|I||J|\right|
 \le \min\left(\frac{|I|}{|A|},\frac{|J|}{|B|}\right).
\]
For the Fibonacci system paired with the unit \(\varphi^k\) for odd \(k\ge3\), one may use \(A=1,\ B=F_k\) in this formula. Indeed \(\varphi^k=F_k\varphi+F_{k-1}\) and its conjugate is \(-\varphi^{-k}\); its trace is the integer \(a_k\) in \(x^2-a_kx-1\). The relative error is at most \(1/(F_k|I|)\) for every positive-length \(J\). So as these related systems get farther apart, all their second-system endings become nearly independent of any *fixed* Fibonacci ending in relative error, despite exact resonance. This is a bound on limiting frequencies for separately fixed systems; it is not a uniform prime estimate as \(k\) varies with \(X\), nor a useful relative guarantee when \(|I|\) is too small.

## Full small table

For \(a_1=1,a_2=4\), write \(r=1/\varphi\), \(s=r^3\). The pair \((A,B)=(1,2)\) gives the following probabilities. Row and column names are complete low-first blocks.

| Fibonacci / a=4 | 0 | 1 | 2 | 3 | (0,4) |
|---|---:|---:|---:|---:|---:|
| 0 | \(s/2\) | \(s/2\) | \(s/2\) | \(s\) | \(s^2/2\) |
| (0,1) | \(s/2\) | \(s/2\) | \(s/2\) | **0** | \(s^2/2\) |

In particular the digit 3 in the second system **forces** the Fibonacci block 0 for every nonnegative integer, not just with density one: the arcs are disjoint from the other row's image except possibly at endpoints, which the integer orbit cannot hit. The product prediction for the excluded pair is \(r^2s>0\), despite each event separately being common. The previous pair \((0,1)\) of one-digit choices is [the less severe first example](../2026-12-09-chang-verwee-resonant-quadratic-endings/README.md).

Exact replay rule: represent endpoints as \((u,v)\) for \(u+vr\), with \(r^2=1-r\). For a stable parameter \(t\) and recurrence coefficient \(a\), use the raw interval with endpoints \(-t(d+t),-t(d+t-1)\) for \(d=0,\dots,a-1\), and \([t^2(a+t-1),t^2(a+t)]\) for the length-two block. For row interval \([l,h]\) and column \([L,H]\), compute doubled overlap \(\sum_{j=-4}^4 \max(0,\min(2h,H+j)-\max(2l,L+j))\); this finite range contains every overlap in the table. Comparisons are exact by writing \(2(u+vr)=(2u-v)+v\sqrt5\) and comparing squares in opposite-sign cases. The hosted replay gave doubled row values \([s,s,s,2s,s^2]\) and \([s,s,s,0,s^2]\).

Next: replace the coarse bound by the actual signed error in higher-width rectangles, or test how much resonance remains in higher-degree systems that share only a proper subfield.
