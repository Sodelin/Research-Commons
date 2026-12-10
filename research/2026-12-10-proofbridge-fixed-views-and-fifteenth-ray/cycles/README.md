# Exact finite lengths on the 107/15 ray and its conical tail

Nolan Downard and Dot, December 10, 2026. Use the diameter-six menu {0,1,2,3,6} and the signed coordinates z=(p2,p3,p6). Let N(z) denote the minimum selected rows of a single alternating simple cycle, so its edge length is 2N(z). This resolves finite lengths in a new sector of the previously computed diameter-six slope fan.

For z*=(-4,-1,1) and every integer m>=1,

    N(m z*) = ceil((107m-20)/15) + [m = 2 mod 15].

In particular there are infinitely many one-row failures of the rounded affine bound, not just an early exception. The normalized discrepancy N(m z*)-107m/15 has minimal period 15: the formula has period 15, and any period P requires 107P/15 to be an integer. The full signed profile of z* on the menu is (-1,5,-4,-1,1).

## Lower bound and global slack-one obstruction

Use q=(-35,-47,-80) and the integer potential h obtained by shortest paths with edge weight 15n-q·d, where n is the selected-row cost and d is the profile increment. The replay regenerates 2,513 transitions and checks h(0)=0, h(649)=-20, and nonnegative slack 15n-q·d+h(u)-h(v) on every transition. Summing gives total slack 15n-q·z+20 on an accepted path. Thus, put

    F(z) = ceil((q·z-20)/15),   r(z) = 15 F(z)-q·z+20.

The rounded lower bound is F, with r in {0,...,14}. The verified closure of the two-layer state graph consists of 679 reachable states, 650 at slack zero and 29 at slack one. The only reachable terminal layer is zero. To check closure, start at (0,0), extend by every edge that keeps accumulated slack at most one, and deduplicate (state,slack); this is exact because slack is nonnegative and cannot decrease later. Therefore no accepted path has total slack one, and globally N(z)>=F(z)+[r(z)=1]. For z=m z* the condition is exactly m=2 mod 15.

## Attaining words and reproducibility

All 15 skeleton words in certificate.json visit state 19. The three tight return words there are:

| Return | Displacement | Selected rows | Word |
| --- | --- | ---: | --- |
| A | (-3,0,0) | 7 | 16 s 10 10 60 12 12 12 |
| B | (-7,-5,3) | 16 | 16 62 10 62 13 13 63 13 63 16 12 s 12 60 12 12 12 |
| C | (-4,0,1) | 4 | 62 02 12 12 |

Here s skips the row. The finite certificate gives nonnegative counts of these returns for every base m=1,...,15. Insert them before the first skeleton departure from state 19; each return preserves the rest of the path. Summing the checked displacements and costs shows that the 15 augmented bases attain the displayed formula. Inserting five further A, three B and six C adds 15z* and costs 107, so each base extends through its entire residue class and preserves the lower-bound surplus.

## Exact finite lengths throughout a three-dimensional tail

More generally, let (a,b,c) be the real coordinates of an integer profile z in basis (A,B,C). For every integer z with

    a >= 2/3,   b >= 1,   c >= 7/5,

the same computation gives N(z)=F(z)+[r(z)=1]. In fact this equality holds on all 15 translates by Z_{>=0}A+Z_{>=0}B+Z_{>=0}C of the skeleton displacements, a slightly larger family.

The pump lattice has determinant 15 and lies in the kernel of the surjective map z↦q·z mod 15, so it is that kernel. The skeletons represent the 15 classes because the augmented displacements have q·(m z*)=107m, which runs through all residues. Each skeleton of displacement d already attains the strengthened lower bound at d, as its slack is the least allowed for its class. Adding nonnegative integral pump counts preserves slack and adds exactly the linear increment to both the attained row count and the strengthened lower bound. Finally, for (p2,p3,p6) the scaled pump coordinates are

    (3a,5b,5c)=(-p2-p3-4p6, -p3, 5p6+3p3).

The coordinatewise maxima of these triples over the 15 skeletons are (2,5,7). Thus a profile in the stated tail minus its own residue's skeleton has three nonnegative pump coordinates, and its same-residue difference makes them integral. This proves the tail formula, but not the exact minimum for profiles outside the covered translates.

Run node verify.js with certificate.json. It rebuilds the 650-state graph, verifies the potential inequalities and slack-one closure, checks all skeletons and pumps, and independently verifies 150 literal cycles on the ray and 1,875 literal geometries inside the translates. The unbounded argument uses the existing sweep correspondence and the checked return words, not an extrapolation of the finite census. The sweep-to-geometry correspondence and the whole finite upper construction are not Lean-checked.

Use node verify.js --snapshot to regenerate [the exact low-slack graph](../low-slack-snapshot.json) from the 2,513 transitions. The companion [LowSlack.lean](../LowSlack.lean) verifies layer-one closure and excludes terminal 649 on that snapshot for arbitrary path length; arcs of slack at least two cannot occur on a slack-one walk by nonnegativity. [FifteenthRay.lean](../FifteenthRay.lean) verifies the rounded-slack residue criterion and exact arithmetic pump.
