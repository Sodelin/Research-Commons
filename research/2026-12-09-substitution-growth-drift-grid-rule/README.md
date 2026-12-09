# From a substitution rule to its growth, drift, and comparison grid

Dec. 9, 2026. Follow-on to the [cube-root lattice decoder](../2026-12-09-e3-cube-root-lattice-decoder/README.md). This is a finite exact method, not a result about primes or a claim that eigenvalues determine aligned symbols.

Take integers p>c≥2 and σ(X)=X^(p−c)Y, σ(Y)=X^(pc). Give X and Y nonempty fixed finite terminal words of lengths a₀,b₀. Let a_t,b_t be their physical lengths after t substitutions, and put D_t=b_t−c a_t. Expanding the next blocks gives
```
a_(t+1)=p a_t+D_t,
D_(t+1)=−c D_t.
```
Hence D_t=D₀(−c)^t, and a_t=p^t(a₀+D₀/(p+c))−D₀(−c)^t/(p+c); the coefficient of p^t is (p a₀+b₀)/(p+c)>0. Both physical lengths are Θ(p^t). The standard (4,−2) terminal lengths 2,8 have D₀=4, hence D_t=4(−2)^t.

## A directly predicted algorithmic bound

Let g=gcd(p,c). Then g^t divides a_t and b_t: it divides D_t and it divides p a_(t−1) by induction. If the initial lengths are p−c and pc, they themselves are multiples of g and D₀=c², giving the stronger common divisor g^(t+1). Either bound suffices.

In a full top-tile merge, the difference of the two starts of any pair of depth-t blocks lies in g^t Z (or a fixed translated coset for a fixed relative shift). Recursing to child pair overlaps preserves membership in the child coset since child starts are multiples of g^(t−1). At depth t the overlap range is O(p^t), with O((p/g)^t) table entries per fixed label pair and residue. Each entry uses bounded branching. A top stream of depth s has O(p^s) letters. Splitting k=s+t and balancing p^s with (p/g)^t gives exact joint comparison in
```
soft-O(N^e),  e = log(p/g)/(log p + log(p/g)),
```
time and space at fixed p,c, alphabet and residue modulus, with N=Θ(p^k) and comparable fixed seed lengths. Examples: (p,c)=(4,2) gives e=1/3; (6,3) gives e=log(2)/log(12)≈0.279. With g=1 the divisibility argument alone offers no gain over the generic square-root layout. No claim of optimality; finer gcds or order may offer further savings. Exact arithmetic replay checked 4,301 length/divisibility updates for 253 parameter pairs 3≤p≤24, 2≤c<p.

## What the matrix knows and what it forgets

The count matrix works in arbitrary finite alphabet dimension and acts on length/count observables; characteristic-polynomial recurrences and initial data give their rule, and repeated modes can introduce polynomial factors. The *observable* can suppress a mode (here D₀=0 makes the drift vanish). The matrix alone does not recover symbol placement: XXY and XYX have identical child counts but different Y positions. The overlap recursion uses the actual ordered child lists, not just the growth identity. For a different system first ask what the observable is, compute its recurrence, then test the grid or any other additional structure before concluding an algorithmic gain.

## Independent-family execution check

I instantiated the overlap decoder at (6,−3) with terminal lengths 3 and 18, using repeated labels in the second word. Direct checks matched 210 residue totals across depths 0–6 and q=1,2,3,5,8,11. Two different contraction cutoffs gave identical exact totals at depths 8, 10 and 12. At depth 12 the containing lengths total 34,831,174,581 sites, with 2,489,277,000 mismatches in each of the three residues mod 3, using 1,298 top overlap events and 2,689 cached overlap states at the first cutoff. The large case was not literally materialized; a tie of these three finite totals is not a limit theorem.

## Can the exponent be designed to approach zero?

Yes, as a family of *different* fixed substitutions. Put p=2c. Then g=c and the number of offset cells at the lower scale is only O(2^t) while top length grows as (2c)^s. The exponent is log 2/log(4c), tending to zero as c grows. This is a statement about one fixed grammar at a time: branching and representation constants grow with c, so it does not give a uniform negligible-time algorithm if c grows with the input. Nor does packaging m steps of one grammar create the gain: growth changes p→p^m and the guaranteed grid factor g→g^m, so both logarithms in the exponent multiply by m and the ratio is unchanged.
