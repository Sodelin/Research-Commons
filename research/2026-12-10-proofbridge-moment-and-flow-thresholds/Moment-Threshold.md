# Exactly N moments can be necessary for local N-gon recovery

Nolan Downard and Dot, December 10, 2026. This is a hand-proof sharpness construction for the preceding [capped-polygon local stability theorem](https://github.com/Sodelin/Research-Commons/blob/f91f6c3dfe7645ea47b6c140cc7f88385e1ccefc/research/2026-12-10-proofbridge-two-view-bounds/Polygon-Local.md), not a claim about the minimum number of arbitrary continuous summaries or Gardner's unrestricted Problem 1.5.

Let N≥3, Z=X+iY be uniform on the circumradius-one regular N-gon rotated by α=π/(4N), and take first view x and second view y. The x-coordinates of the vertices are distinct: equal cosines for two distinct vertices would imply Nα/π+j+k is an integer multiple of N, which its fractional part 1/4 prevents. The centroid is zero. Rotation by a primitive Nth root ω forces E[Z^a Z̄^b]=0 unless a−b is a multiple of N. In degree <N this leaves only powers of |Z|², so every homogeneous monomial odd in X has zero mean: the zero-frequency projection is its circular average, which vanishes by x reflection.

The top harmonic has an exact nonzero value. In the origin triangle with consecutive vertices v,ωv, normalized simplex integration gives
E[(s v+tωv)^N]=2v^N·(sum from j=0 to N of ω^j)/((N+1)(N+2)) = 2e^(iNα)/((N+1)(N+2)).
Indeed the simplex average of s^k t^(N−k) is 2k!(N−k)!/(N+2)!, canceled by the binomial coefficient. All triangles have equal area and the same v^N. In the expansion of X Y^(N−1), only Z^N and Z̄^N have nonzero expectation (any zero harmonic vanishes by x oddness). Hence
E[X Y^(N−1)] = 2^(1−N) Re(i^(−(N−1)) E[Z^N]).
For α as chosen its magnitude is 2^(1−N)√2/((N+1)(N+2)), regardless of parity.

Apply the two area-preserving shears (x,y)↦(x,y±s x), for real s arbitrarily small and nonzero. They give distinct convex N-gons and the same full first-view profile, since every vertical chord is translated. All moments of the second view of order <N agree exactly, because the odd powers of s are multiplied by mixed moments odd in X of total degree <N. At order N the difference has nonzero linear coefficient 2N E[X Y^(N−1)] and all higher terms have odd degree ≥3. For an explicit neighborhood, put M=|E[X Y^(N−1)]|. For |s|≤1 the total higher-degree discrepancy is at most 2^(N+1)|s|³ by |X|,|Y|≤1 and the binomial sum. If also |s|²≤NM/2^(N+1), the magnitude of the total discrepancy is at least NM|s|. Thus degree N is genuinely needed within this ordered polynomial-summary protocol.

The standalone Lean file verifies the algebraic parity step for finite integer-coefficient polynomials. The complex geometry, exact integration, and inequality over the reals above are not kernel-checked here.
