# Lattice LP limit for unrestricted measurable competitors

Let \(K\subset\mathbb R^2\) be a compact convex body, and let \(u_1,\dots,u_m\in\mathbb Z^2\setminus\{0\}\), \(m\ge2\), represent distinct X-ray directions. Choose linear forms \(L_i\) with \(\ker L_i=\mathbb R u_i\). One nonsingular affine change of coordinates before this statement is permitted. Let \(D=[-R,R]^2\) contain, with a positive padding, the intersection of the measured strips \(L_i^{-1}(L_iK)\) for any chosen two different directions. Every measurable competitor lies in this envelope almost everywhere by nonnegativity of its matching projections.

Write \(\epsilon_n=1/n\). Let \(S=\sum_i\|u_i\|_2\). Let \(b_n>0\) tend to zero and, for all sufficiently large \(n\), satisfy \(b_n\ge(1+S/2)\epsilon_n\). Thus a collar of order one lattice cell is sufficient for a fixed menu. For each \(n\) define the following finite LP. Its variables are \(w_z\) for \(z\in D\cap\epsilon_n\mathbb Z^2\).
\[
\begin{array}{ll}
\text{maximize} & \sum_{z\in K} w_z\\
\text{subject to} & -\epsilon_n^2\le w_z\le\epsilon_n^2,\\
& \sum_{z:L_i(z)=t} w_z=0\quad\text{for every attained fibre of each }L_i,\\
& w_z\ge0\quad\text{if } z\in K,\ \operatorname{dist}(z,\partial K)>b_n,\\
& w_z\le0\quad\text{if } z\notin K,\ \operatorname{dist}(z,\partial K)>b_n.
\end{array}
\]
The objective sum is over grid variables in \(K\). A site inside the collar has no sign constraint. Let \(V_n\) be the optimal value. Then
\[
 \boxed{\displaystyle\lim_{n\to\infty}V_n
 =\frac12\max\{|K\triangle E|:\ E\text{ measurable and has all the same chosen X-rays as }K\}.}
\]
A zero limit is equivalent to measurable uniqueness. This limit includes zero-gap competitors, but is not a finite stopping criterion, a bound on the number of weight labels, or a solution to Gardner 2.8. A membership/distance oracle for an arbitrarily specified \(K\) is not claimed. Once the grid signs and membership have been supplied, each LP has rational coefficients and an exact rational optimizer.

## Proof

**Continuum objective.** On a bounded square containing the strip envelope let the continuum feasible functions \(h\) be real, bounded by \(|h|\le1\), with \(h\ge0\) inside \(K\), \(h\le0\) outside \(K\), and \((L_i)_\#(h\,dx)=0\) in every direction. They correspond to feasible box-densities \(g=1_K-h\). The maximum of \(\int_K h\) exists by weak-* compactness; the irrelevant unbounded competitor support is excluded by the strip envelope. The local extreme-point/purification argument in the companion note `gardner-robust-gap-rational-atomic-equivalence.md` (or Kemperman's strongly rich theory) applies on this square without any gap requirement and with no fixed region. It gives an indicator maximizer \(g=1_E\). Zero total integral implies \(\int_K h=|K\setminus E|=\tfrac12|K\triangle E|\). Call this maximum \(V\).

**Upper bound.** On the square cell \(z+[-\epsilon_n/2,\epsilon_n/2)^2\) put the constant \(H_n=w_z/\epsilon_n^2\), and put zero on cells not indexed by \(D\). Equivalently \(H_n\,dx\) is the convolution of \(\sum_z w_z\delta_z\) with the common uniform probability measure on that square cell. Thus the continuous projections vanish exactly, not approximately. The functions are uniformly bounded by one on a common padded square. Any weak-* subsequential limit \(H\) remains bounded by one and has zero pushforwards by bounded marginal tests. For each fixed positive distance from the boundary, eventually the cell centres have that same sign side and are outside the shrinking collar; hence \(H\) has the continuum sign restrictions almost everywhere. The discrepancy between the objective and \(\int_K H_n\) is at most the total area of cells meeting the boundary, bounded by the area of the \(2\epsilon_n\)-neighbourhood of the compact null set \(\partial K\); this tends to zero. Apply this to an optimal subsequence realizing the limsup (Banach–Alaoglu and separability of \(L^1\) give a weak-* convergent subsequence on this bounded set). Therefore \(\limsup V_n\le V\).

**Lower bound, with a linear-width collar.** Fix any continuum feasible \(h\), extended by zero, and let \(h_r=h*\rho_r\) for a smooth nonnegative probability mollifier supported within radius \(r=\epsilon_n/4\). The compact directional-primitive argument in the companion note gives \(h_r=\prod_i D_{u_i}F_r\) with \(F_r\in C_c^\infty\). With \(T_a f(x)=f(x-a)\), define the centred difference
\[
 f_n=\epsilon_n^{-m}\prod_i T_{-\epsilon_nu_i/2}(I-T_{\epsilon_nu_i})F_r
 =\int_{[-1/2,1/2]^m} h_r\!\left(\,\cdot-\epsilon_n\sum_i s_i u_i\right)\,ds .
\]
It has a common padded compact support and lies in \([-1,1]\). For each cell offset \(a\in Q_n=[-\epsilon_n/2,\epsilon_n/2)^2\), put weights at the **fixed** grid sites \(z\), with \(w_z(a)=\epsilon_n^2 f_n(z+a)\). All nonzero samples lie on sites in \(D\) for large \(n\) because of the fixed padding. The original value contributing to \(w_z(a)\) is within distance \(r+\epsilon_n S/2+\epsilon_n/\sqrt2 < b_n\) of \(z\). Therefore weights satisfy the prescribed signs outside the collar. Each fixed-grid fibre sum vanishes exactly by telescoping its difference factor; translating the sample argument by \(a\) does not change the active grid fibre pairings. This gives a feasible LP point for every offset, even if the constructed real weights are not rational; the optimum is attained rationally because the classified LP data are rational.

Average the objective over \(a\in Q_n\) with normalized Lebesgue measure. The average is exactly \(\int_{U_n} f_n\), where \(U_n=\bigcup_{z\in K\cap\epsilon_n\mathbb Z^2}(z+Q_n)\). The difference \(U_n\triangle K\) is confined to the \(2\epsilon_n\)-neighbourhood of the boundary, so this average differs from \(\int_K f_n\) by a vanishing term. Moreover \(f_n\) is an average of translates of \(h\) by vectors of size at most \((S/2+1/4)\epsilon_n\); in particular \(f_n\to h\) in \(L^1\). Since the maximum is at least the average, \(\liminf V_n\ge \int_K h\). Maximizing over \(h\) gives \(\liminf V_n\ge V\).

There is also a one-sided quantitative rate \(V_n\ge V-O_{K,u}(\epsilon_n)\). For the first error use that a neighbourhood of radius \(t\) of a rectifiable compact convex boundary has area \(O_K(t)\) (cover the arclength parametrization by \(O(1+\operatorname{perimeter}(K)/t)\) balls of radius \(2t\)). For the second error, move the translates onto \(1_K\) rather than assuming regularity of \(h\): for each \(\tau\), \(\left|\int_K T_\tau h-\int_K h\right|\le |(K-\tau)\triangle K|\le 2\operatorname{diam}(K)\|\tau\|_2\), by integrating the interval cross-sections of \(K\) parallel to \(\tau\). These constants are uniform over the feasible \(h\). No corresponding explicit upper convergence rate is asserted.

**Interpretation.** A fixed rational direction menu makes the lattice telescoping exact. Two independent projections give a universal bounded support envelope. The cell weight cap carries area, and the sign constraints outside a shrinking collar enforce that a nonvanishing limit is inside-minus-outside. Dropping the cell cap would lose this compactness argument; demanding exact sign at every lattice site would lose the lower bound for zero-gap switches. Exact finite weighted switch obstructions of bounded cardinality do not by themselves certify the LP limit is zero.

## Sources and scope

The companion note links Kemperman (1990/1991) for measurable-versus-box-density purification and Gardner's current update for the fixed-menu example and the still-open Problem 2.8. This is a self-contained grid-limit reduction using those established facts; priority for the particular LP formulation is not asserted, and it is not Lean-compiled. One-dimensional X-rays are identified by their pushforward measures; the companion note also gives a simultaneous a.e.-to-pointwise repair if needed.

## Why even a positive optimum at every finite resolution proves nothing by itself

Take the coordinate directions and the triangle \(K=\{(x,y): x,y\ge0,\ x+y\le1\}\). Matching coordinate projections confine a competitor to the unit square a.e. The additive function \(x+y-1\) integrates to zero against \(h=1_K-1_E\), but is strictly negative against every nonzero signed discrepancy off its null line. Hence \(V=0\). Nevertheless, for \(\epsilon=1/n\) and collar \(b_n=2\epsilon\), use the four corners of the \(\epsilon\)-square with lower-left corner \(z=(k/n,1-k/n)\) for each even \(2\le k\le n-2\). Only \(z\) belongs to \(K\); all four points lie within \(\sqrt2\epsilon\) of its boundary. Give the two diagonal corners including \(z\) weight \(+\epsilon^2\), and the other corners \(-\epsilon^2\). Each square has zero row and column sums; they have disjoint column pairs and preserve the per-site weight cap. Their objective values add to \(\lfloor(n-2)/2\rfloor\epsilon^2=\Omega(\epsilon)\). This rules out a general \(o(\epsilon)\) upper error in this formulation, not an \(O(\epsilon)\) upper bound.
