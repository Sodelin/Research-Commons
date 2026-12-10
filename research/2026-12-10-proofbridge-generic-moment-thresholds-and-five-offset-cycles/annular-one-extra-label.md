# Effective annular crossing bound for any one additional offset

This is a follow-up hand lemma, not needed for the [preceding exact three-offset or specific ±(a+D) certificates](https://github.com/Sodelin/Research-Commons/blob/b84bc4d1dff66e3e5905b9f4f946892f27f58b04/research/2026-12-10-proofbridge-noncentral-annulus-and-weighted-support/three-offset-annulus.md). Start with normalized integer offsets \(0,a,D=a+b\), coprime \(a,b>0\), and prescribe \((bm,-Dm,am,0)\) on the triple and a single additional normalized offset \(t\). Write \(\delta=t-a\) for its middle-shifted displacement, and \(c_t\) for its canceled-pair count. No claim is made for simultaneous distinct extra offsets.

Represent \(\delta=ak+D\ell\) with integers \(k,\ell\) and \(\ell\ne0\), and put \(q=|\ell|\), \(g=\gcd(k,q)>0\). All integer \(\delta\) admit such a choice. Define
\[
\begin{aligned}
 C_+(k,q)&=\begin{cases}
 k+2q-g-1,&k>-q,\\
 -k+g-3,&k\le -q,
 \end{cases}\\
 C_-(k,q)&=\begin{cases}
 k+g-1,&k\ge q,\\
 -k+2q-g-1,&k<q.
 \end{cases}
\end{aligned}
\]
Use \(C_+\) when \(\ell>0\) and \(C_-\) when \(\ell<0\). The excluded instance \((k,\ell)=(-1,1)\) is an existing base edge, not an extra label. Then every simple cycle obeys
\[
 |m|\le 1+2C_{\operatorname{sign}(\ell)}(k,q)c_t.
\]
In particular \(C=0\) for representatives \((k,\ell)=(0,1),(-2,1),(0,-1)\), namely \(\delta=D,b-a,-D\), when the offset is distinct from the base triple. No number of cancellations at that single extra offset can then allow \(|m|\ge2\). The \(b-a\) case overlaps the complementary-middle slice of the separate parallelogram theorem; \(D,-D\) are different menus. For \(C>0\) this gives a lower bound, not an exact minimum or any universal sharpness.

## Valid embedding and crossing count

Use the same cylinder cover \(x_{\rm layer}=as+Dh\), deck \((D,-a)\), but put the row at \((s-\epsilon,h)\) with \(0<\epsilon<1/(2q+2)\) irrational; put columns at \((s,h)\). The base lower and middle segments cover every integer horizontal line; the base upper edges cross each open horizontal band as parallel diagonals. Draw the extra edge from \((s-\epsilon,h)\) to \((s+k,h+\ell)\). Its vector is \((k+\epsilon,\ell)\). For a row vertex to lie on that line, relative first and second coordinates \((u,v)\in\mathbb Z^2\) would satisfy \(\ell u=(k+\epsilon)v\), which by irrationality implies \(u=v=0\). For a column vertex, the equation is \(\ell(u+\epsilon)=(k+\epsilon)v\), which implies \(v=\ell,u=k\). Thus no nonincident vertex is hit. The row calculation also rules out collinearity of two distinct translates of the extra edge; the family stays disjoint upon quotient, including each edge's own different deck lifts. It is not parallel to a base diagonal unless the displacement is the existing base upper one. No extra edge is horizontal.

Translate the considered row representative to \((-\epsilon,0)\). It crosses exactly \(q-1\) base horizontal lines in the interiors of edges. In any unit vertical band \(n<y<n+1\), the upper base diagonals are precisely the integer level lines of
\[
 U=x+(1-\epsilon)(y-n)+\epsilon.
\]
Write \(B=k+\epsilon\). For \(j=0,\ldots,q-1\), while traversing the segment upward the two endpoint values of \(U\) on band \(j\) are \(Bj/q,\ B(j+1)/q+1-\epsilon\). While traversing downward they are \(Bj/q+1-\epsilon,\ B(j+1)/q\). The number of diagonal crossings is the number of integers strictly between these endpoints, summed over the bands. All cuts involving a band boundary already belong to the horizontal count and none is at a vertex.

The slope of \(U\) in the direction of travel has the sign of \(k+q+\epsilon(1-q)\) in the upward case, and of \(k-q+\epsilon(1+q)\) in the downward case. The small irrational perturbation cannot change the floor or ceiling of a nonintegral endpoint base value (its denominator divides \(q\)), and shifts an integral endpoint only in the direction of its explicit epsilon coefficient. Let \(g=\gcd(k,q)\), so among \(1,\ldots,q-1\), exactly \(g-1\) indices have integral \(jk/q\), and \(q-g\) have nonintegral values. Summing the strict integer counts (ceiling of the upper endpoint minus floor of the lower endpoint minus one) gives the diagonal totals
\[
\begin{array}{c|c|c}
 &\text{direction condition}&\text{diagonal count}\\\hline
 \ell>0&k>-q&k+q-g\\
 \ell>0&k\le-q&-k-q+g-2\\
 \ell<0&k\ge q&k-q+g\\
 \ell<0&k<q&-k+q-g .
\end{array}
\]
For instance in the upward increasing case the per-band count is \(\lceil(j+1)k/q\rceil-\lfloor jk/q\rfloor\); the base contributions telescope to \(k\), and the \(q-g\) nonintegral internal endpoints each contribute one. In the upward decreasing case the endpoints' integral corrections add \(2(g-1)\) to the reverse telescoping total \(-k+(q-g)-2q\). In the downward increasing case corrections add \(2g\) to \(k+(q-g)-2q\); in the downward decreasing case no correction is needed, giving \(-k+(q-g)\). Adding \(q-1\) proves the formula.

The base annular winding is \(-m\), and the extra signed histogram is zero, so it adds no net horizontal displacement. Every extra edge creates at most \(C\) proper self-intersections of the selected cycle; there are \(2c_t\) such edges. No other edge-interior intersections occur and no triple point occurs. Splitting at self-intersections as in the preceding annular proof gives \(|m|\le1+2Cc_t\). One can minimize \(C\) over choices of the lift: if one choice gives \(C_0\), a better candidate must have \(q\le C_0+1\) because the \(q-1\) horizontal crossings are mandatory in this drawing. This is a finite exact computation.

The companion replay checks the closed formula against exact rational endpoint floor sums (perturbation in the verified small region) and compares those sums independently with strict oriented segment intersection counts over a covering-grid rectangle. It does not replace the cylinder and winding proof and does not formalize geometry in Lean.

Method precedent: [M. Fazeel Anwar, Closed formulas for the permanents of structured matrices, arXiv:2611.17812](https://arxiv.org/abs/2611.17812), [§5.19, PDF p. 48](https://arxiv.org/pdf/2611.17812#page=48), uses a lattice-cylinder quotient and Jordan winding for a different directed permutation problem. No priority claim is made for that method.
