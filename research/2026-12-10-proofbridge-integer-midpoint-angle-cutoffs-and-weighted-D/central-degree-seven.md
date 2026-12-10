# Degree seven is universal for central references outside finitely many additional angle classes

**Scope of this alternative:** the later [universal odd-seven interval certificate](central-exact-angle-cutoff.md) removes the candidate set entirely. This file retains a shorter algebraic route to the finite-exception upper bound and the explicit transcendental example.

There is a finite set \(\mathcal E\) of larger projective cyclic cross ratios, of cardinality at most \(6600\), such that every four-direction menu with \(\lambda\notin\{2,3,4\}\cup\mathcal E\) gives a local pairwise Hausdorff Lipschitz inverse from actual directional moments through degree seven at every strict centrally symmetric reference hexagon, allowing unrestricted nearby strict hexagon competitors. The set is specified by explicit polynomials below; the theorem does not enumerate its members, assert that any are genuinely bad, or claim they can be ignored.

In the explicit obstructed interval \([2.5923,2.6392]\) from the companion continuum theorem, this proves **exact universal worst-reference cutoff seven for every larger ratio except at most those finitely many values**. The lower bound is an actual pairwise Hölder obstruction, while the upper bound is the full local Lipschitz estimate on unrestricted nearby strict competitors.

## Odd higher-rank criterion

Use the normalized strict central shape \((a,b)\) and the odd degree-one/three coefficient matrix \(M\) from the universal odd proof. Its only possible singularity inside the strict chart is the irreducible degree-six invariant polynomial
\[
 D(a,b)=\operatorname{primitive}\bigl(
 40s_1^4s_2-360s_1^3s_3-48s_1s_2s_3-16s_3^2\bigr),
 \quad (s_1,s_2,s_3)=e_j(a+b-1,1+a-b,1-a+b),
\]
where "primitive" means remove the common integer coefficient content. For why irreducible: its leading coefficient in \(a\) is the constant 4. The specialization \(b=-3\) reduces modulo 71 to
\[
 4a^6-24a^5-14a^4+14a^3-29a^2+25a-28.
\]
Neither \(a^{71^2}-a\) nor \(a^{71^3}-a\) has a nonconstant gcd with this polynomial (replayed by exact modular exponentiation). Thus it has no factor of degree at most three, and is irreducible modulo 71. Since the leading \(a\)-coefficient was constant and remains nonzero at the specialization, any nontrivial bivariate factorization over \(\mathbb Q\) would retain positive \(a\)-degrees on specializing, contradicting the irreducible specialization. There is also no nonconstant factor of \(a\)-degree zero, again by the leading coefficient.

Off \(D=0\) the odd tangent is killed already through degree three. On \(D=0\) sort the turns by a cyclic/reflected relabeling as in the universal odd proof. There the rank is exactly five, with null vector \(h\) defined as the signed cofactors of row zero of \(M\); in particular its last component is nonzero on the sorted strict singular locus. Form the homogeneous directional polynomials \(B_5(U,V)\) and \(B_7(U,V)\) (of degrees five and seven, respectively) for that velocity by exact boundary moment differentiation. Their coefficients are polynomials in \(a,b\).

Consider the homogeneous Sylvester map
\[
 \mathrm{Sym}^6\oplus\mathrm{Sym}^4\longrightarrow\mathrm{Sym}^{11},
 \qquad (A,B)\longmapsto A B_5+B B_7.
\]
Use descending \(U\)-power monomial bases, seven columns from the first summand before the five columns from the second. Let \(\Pi(a,b)\) be the determinant of the first nine rows and first nine columns of this \(12\times12\) map. If \(B_5,B_7\) have four distinct common projective roots, then all columns are polynomials divisible by those four linear factors; their image space has dimension at most eight. Hence \(\Pi=0\). This argument treats possible roots at infinity without exceptions.

At the strict diagonal witness \(a=b=c_0=(1+\sqrt{17})/4\), the earlier normalized odd null vector has last coordinate 1; the signed cofactor vector is its nonzero scalar multiple. Using the normalized vector on this diagonal, the selected minor modulo \(2a^2-a-2\) is
\[
 -\frac{24801688103}{1618781329686528}a
 -\frac{814100894897}{67988815846834176},
\]
which is nonzero at \(c_0\). Scaling to the cofactor vector scales the minor by a nonzero ninth power. Thus \(\Pi\) does not vanish at this point of \(D=0\), so \(D\) does not divide \(\Pi\).

## Finiteness, angle set, and the local inverse

The rational polynomials \(D,\Pi\) have no common component over \(\mathbb C\): otherwise irreducibility over \(\mathbb Q\) and rational coefficients, or the nonzero resultant over \(\mathbb Q(b)\), would force a common factor over \(\mathbb Q\). They have finitely many intersections. A degree bound follows directly from the integration: a degree-\(d\) moment derivative row has shape degree at most \(d+1\); the cofactors deleting a degree-one row have degree at most \(2+4\cdot4=18\). Consequently \(B_5,B_7\) have shape degrees at most \(24,26\), and the chosen nine columns give \(\deg \Pi\le 7\cdot24+2\cdot26=220\). Bézout bounds the complex intersection by \(6\cdot220=1320\) points.

Define \(\mathcal E\) from the real strict sorted shapes satisfying \(D=\Pi=0\). For every such shape, take the larger cyclic ratios of the five four-subsets of the ordered quintic's five distinct real angular roots. The independent odd interval certificate proves that those five roots exist at every sorted strict singular shape, so this defines the set even if the degree-seven form has lower degree in a particular affine angular chart. Each real shape contributes at most five ratios, so \(|\mathcal E|\le6600\). This is a conservative **candidate** exceptional set: a member need not exhibit any actual degree-seven failure.

If \(\lambda\notin\mathcal E\), no odd degree-one/three null line at a strict central reference can vanish on all four measured angles at both degrees five and seven. Otherwise the common-root condition forces \(D=\Pi=0\), and that quartet's ratio belongs to the defining list. Hence the odd tangent is killed through degree seven. The separately established even degree-six theorem for every menu \(\lambda\notin\{2,3,4\}\) kills the even tangent; parity and the strict-chart moment derivative give the pairwise local result. Together with the independent continuum odd degree-six obstruction this proves the claimed exact universal worst-reference degree-seven cutoff away from this finite set in the interval.

**Verification.** The standalone Python 3 + SymPy source exactly regenerates the normalized endpoint minor and verifies the finite-field irreducibility certificate at \(b=-3\). The Bézout step is a mathematical argument, not a finite root count and not a Lean kernel claim. Dependencies for the universal upper are the previous all-central odd rank/quintic certificate and the already proved even degree-six menu classification; the continuum lower is separate.
