# All axial four-normal quartic sign certificates for the repaired Gardner target

Let \(K_0\) be the analytic positive-curvature quartic target of gardner-quartic-first-four-fail-any-fifth-moment.md, and suppose the two axes \(x,y\) are among the measured normals. Add two nonaxial distinct normals \(x+m y,\ x+n y\), where \(m,n\ne0\) and \(m\ne n\). There is a nonzero degree-\(\le4\) polynomial ridge sign separator for this target using these four normals **if and only if**
\[
 36mn+23(m+n)-36=0.
\]
Whenever the relation holds, these four full profiles alone recover \(K_0\) among all measurable sets. Outside the relation this algebraic certificate is impossible at degree at most four; no general uniqueness/no-uniqueness claim follows there from this test. The required sign is the separating sign on the axial support enclosure \(D\).

In particular one can repair the fixed Gardner four by **replacing**, not adding, one direction:
- Keeping \(x,y,2x+y\), replace \(-x+2y\) by \(82x+49y\).
- Keeping \(x,y,-x+2y\), replace \(2x+y\) by \(49x-82y\).
The earlier result requiring one extra fourth moment for the fixed four remains valid. This companion classifies exact low-degree certificates for a different repair mechanism.

## Algebra

The quartic top component of \(Q=(A^2-a^2)(A^2-b^2)-100\), \(a=3x+y,\ b=x-3y\), is
\[
 a^2b^2=9x^4-48x^3y+46x^2y^2+48xy^3+9y^4.
\]
The two pure powers can be adjusted with \(x^4,y^4\) directly. Dividing the mixed coefficients by \(4,6,4\), the remaining normalized vector is \((-12,23/3,12)\). Each nonaxial fourth power contributes a vector proportional to \((1,m,m^2)\) when \(m\ne0\), and likewise for \(n\). Such two vectors satisfy the relation \(s_2=(m+n)s_1-mn\,s_0\) on any point of their span, and that relation cuts out their full plane since \(m\ne n\). Applying it to the required vector gives precisely \(36mn+23(m+n)-36=0\). The quadratic lower term is already axial because \(a^2+b^2=10(x^2+y^2)\); the constant is automatic. Thus the displayed relation makes the known sign separator a polynomial sum of the four forms. The prior strict sign and support-enclosure proofs then give uniqueness. At \(m=1/2\) the repaired value is \(n=49/82\); at \(m=-2\) it is \(n=-82/49\).

## Necessity for the full degree-\(\le4\) polynomial class

Any nonzero polynomial sign separator \(S\) for \(K_0\) on \(D\) vanishes all along the smooth oval \(\partial K_0\), since there are strict two-sided neighbourhoods inside \(D\); weak sign inequalities holding a.e. also force boundary zero by continuity. In \((a,b)\) coordinates the oval equation can be written
\[
 b^2=A^2-\frac{100}{A^2-a^2}.
\]
The rational function on the right has simple poles at \(a=\pm A\), so it is not a square in \(\mathbb R(a)\). Therefore the degree-two-in-\(b\) equation is irreducible over \(\mathbb R(a)\). Its primitive polynomial form \(Q\) is irreducible over \(\mathbb R[a,b]\) as well: the two \(b\)-coefficient polynomials have greatest common divisor one, and Gauss's lemma applies. Explicitly, divide \(S\) by the quadratic in \(b\) over \(\mathbb R(a)\) and write the remainder \(s_0(a)+s_1(a)b\). If \(s_1\) were not identically zero, its identity on any suitable open oval arc would give \(b=-s_0/s_1\) and force the nonsquare rational function to be a square, by equality on infinitely many real \(a\). Otherwise the vanishing arc forces \(s_0\equiv0\). Thus \(Q\) divides \(S\) over \(\mathbb R[a,b]\); total degree at most four makes \(S\) a nonzero scalar of \(Q\). The sign is the positive scalar orientation. Hence every such degree-\(\le4\) ridge sign certificate must use the previously computed mixed coefficients, proving necessity.

Classical additive sign uniqueness is the only tomography input beyond the companion's support enclosure. No higher-degree ridge classification, all-competitor characterization outside this relation, Lean proof, or Gardner 2.8 closure is claimed.
