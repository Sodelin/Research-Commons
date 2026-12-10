# Exact ray-count tradeoff for finite old spline degree caps

Fix the explicit quartic \(K\) and its old directions \(x,y,2x+y,-x+2y\). Allowed old data are any finite bank of integrals of finite piecewise-polynomial functions of one old level, with each piece's degree at most \(d\). Allowed new data are ordinary centered raw eighteenth moments at selected new normal lines. Count new directional sensing lines, not how many values an aggregate reports. Among all such designs determining \(K\) over measurable competitors, the exact optimum is
\[
\begin{array}{c|c}
\text{old degree cap }d & \text{minimum new centered raw18 lines}\\\hline
0,\ldots,9 & \text{impossible even with the full angular raw18 spectrum}\\
10,11 & 16\\
12,13 & 12\\
14,15 & 8\\
16,17 & 4\\
18\text{ or higher} & 2 .
\end{array}
\]
The lower bounds apply to every allowed finite old bank and every direction menu smaller than the displayed count, yielding actual wrong measurable competitors matching the recorded data. The upper bounds are particular successful designs, not claims about every old bank. The original full-old profiles plus one centered raw18 problem remains unresolved.

## Closing the middle lower bounds by classical real binary rank

Keep the separation and divisibility argument from centered-raw18-finite-old-degree-hierarchy.md. Here is the exact bridge to rank. In a small true boundary disk avoiding the bank's finitely many old break lines, if the recorded finite feature map determines measurably then finite-dimensional supporting hyperplane separation (and the marker purification argument) gives a nonzero locally weak K-sign polynomial. Boundary sign forces divisibility by \(Q\). For \(d<18\), write the polynomial as \(F+\text{old lower terms}\), with \(F\) a nonzero homogeneous real linear combination of the recorded eighteenth powers. If the new part sums to zero, the all-degree \(D(Q\cdot)\) injectivity forces the entire old-only local polynomial zero, impossible for the nonzero supporting functional. Thus \(F\ne0\).

In shape coordinates \(Q_4=U=a^2b^2\), \(Q_2=J=-A^2(a^2+b^2)\), \(Q_0=C\). Writing the weak sign polynomial as \(QR\), its top piece is \(F=UA_0\) with \(A_i=R_{14-2i}\). For every even degree \(18-2i>d\) below the top, the corresponding coefficient must vanish, so
\[
 UA_i+JA_{i-1}+CA_{i-2}=0,\qquad A_{-1}=0.
\]
Set \(T_0=1,T_1=-J,T_i=-JT_{i-1}-CUT_{i-2}\). Then \(U^iA_i=T_iA_0\), and \(T_i\equiv(-J)^i\bmod U\), coprime to \(U\); consequently \(U^{i+1}\mid F\). This requires \(U^k\mid F\) at degree bands \(16/17,14/15,12/13,10/11\) with \(k=1,2,3,4\) respectively. At \(d\le9\) the required \(U^5\) has degree 20, contradiction. That last impossibility also covers knowing the full angular raw18 spectrum: its homogeneous binary defect is determined by 19 distinct directions, so the actual finite-data impostor matching such a sample has the entire spectrum equal.

For each \(k=1,\ldots,4\), the nonzero \(F\) has at least \(4k\) real projective linear factors counting multiplicity, namely at least \(2k\) of each of the two distinct shape axes. It is not a pure eighteenth power. Apply [Reznick, On the Length of Binary Forms, Theorem 3.2](https://arxiv.org/pdf/1007.5485#page=9), the homogeneous version of Sylvester's sign-variation theorem. In any honest representation by \(r\ge2\) distinct real eighteenth powers, the number of real linear factors with multiplicity is no more than the number of cyclic sign changes in the real coefficients, which is no more than \(r\). The transformed shape-coordinate power representation has exactly the same count and signs after normalization (the exponent is even). Thus at least \(4k\) recorded new lines are necessary, replacing the weaker Vandermonde-only middle-row lower bounds.

**Equality structure.** If a determining design uses precisely \(4k\) such lines under one of the four caps below 18, every supporting local separator from a knot-free boundary patch must use all of those lines with nonzero coefficients. In their cyclic projective order the coefficients strictly alternate in sign, because all \(4k\) sign changes are required. Also \(F/(a^{2k}b^{2k})\) has no real projective root and so is definite (positive or negative). In particular no additional real zero or higher multiplicity at a shape axis is possible for the degree-18 separator top. This statement concerns the linear weights of the separator, not the sign of the measured integrals.

## Upper certificates already frozen

For \(d=16,17\), four lines \(a,b,a+b,a-b\) yield the aggregate \((a+b)^{18}+(a-b)^{18}-2a^{18}-2b^{18}\). For \(d=14/15,12/13,10/11\), the exact sparse symmetric designs in centered-raw18-finite-old-degree-sparse-upper.md use 8, 12 and 16 lines: their \(F\) is divisible by the required \(U^k\), the polynomial old correction is of degree at most \(18-2k\), and exact finite Bernstein replay supplies strict sign on the old step-masked active arms. The old support and polygon step tests are finite piecewise constants, so the stated degree caps are honored for arbitrary measurable competitors. The d≥18 upper is the exact two-companion design (at most four old scalars, degree ≤18), and the finite-old one-line actual impostor theorem gives the matching lower bound. These were independently explicit constructions before applying the rank lower bound; no numerical search determines an optimum here.

The new identification is the application of the classical Sylvester/Reznick real rank theorem to the quartic sensing constraint; the rank theorem itself is established prior work. Hand inference using the linked primary theorem and the earlier frozen exact upper replays, not Lean-compiled.
