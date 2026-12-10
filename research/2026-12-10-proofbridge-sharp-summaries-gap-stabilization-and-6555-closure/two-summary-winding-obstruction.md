# Unconditional two-linear-summary obstruction for regular N≥4

For every regular \(N\)-gon \(P\), \(N\ge4\), **two arbitrary continuous linear expectation summaries** cannot identify even its rotation orbit among positive-area convex polygons with at most \(N\) extreme vertices. In particular the companion three-linear-summary oriented construction is unconditionally sharp for all \(N\ge4\). The two functions need not include any centroid coordinate and may be arbitrary polynomials or continuous functions. The same argument is not asserted at \(N=3\).

Let \(f=(f_1,f_2):\mathbb R^2\to\mathbb R^2\) be the pair of continuous test functions, and \(m=\mathbb E_P f\). Center \(P\) at zero. For an oriented unit normal \(n\in S^1\), set \(Q_n=P\cap\{x:x\cdot n\le0\}\). Both central half-polygons have positive area strictly below \(|P|\) and at most \(N\) vertices: a half circle of the regular vertex ring contains at most \(\lceil N/2\rceil\) vertices strictly on its side, and the central cut adds at most its two endpoints. The inequality \(\lceil N/2\rceil+2\le N\) holds for every \(N\ge4\). Vertices on the line count as endpoints.

If any \(Q_n\) realizes \(m\) it is the required smaller-area alias. Otherwise define the continuous loop
\[
w(n)=\frac{\mathbb E_{Q_n} f-m}{\|\mathbb E_{Q_n} f-m\|}\in S^1.
\]
Since \(m\) is the positive area-weighted average of the two complementary half expectations, \(w(-n)=-w(n)\). Every such odd circle map has odd degree and hence nonzero winding. To see this directly, take a continuous real-angle lift \(\psi(t)\) on the universal covering \(t\mapsto(\cos t,\sin t)\), so \(\psi(t+\pi)-\psi(t)\) is an odd multiple of \(\pi\) independent of \(t\) by continuity. Thus the full-turn difference is twice that odd multiple.

If \(f\) is the constant pair \(m\), any other polygon is an alias. Otherwise choose a point \(z_0\) with \(f(z_0)\ne m\), and homothetically shrink the entire family of halves toward \(z_0\): \(Q_{n,s}=z_0+s(Q_n-z_0)\), \(0<s\le1\). Each remains admissible with smaller area than \(P\). If no competitor realizes \(m\) during this deformation, the normalized expectation differences give a homotopy of circle maps preserving degree. On the other hand, as \(s\downarrow0\), \(\mathbb E_{Q_{n,s}} f\to f(z_0)\) uniformly in \(n\), since the supports all approach \(z_0\) uniformly. For small positive \(s\) the normalized loop is contained in a short arc and has degree zero. Contradiction. Therefore some positive-size homothetic half has the exact two reported summaries, and its smaller area excludes rotation equivalence.

Continuity of the original half averages follows from Hausdorff continuity of the central cuts at an interior point, positive areas, and bounded integrands on the compact polygon. The homotopy jointly remains continuous for any positive lower bound on \(s\). No limit with zero area is counted as an alias; it is used only to contradict the winding at a sufficiently small *positive* scale.
