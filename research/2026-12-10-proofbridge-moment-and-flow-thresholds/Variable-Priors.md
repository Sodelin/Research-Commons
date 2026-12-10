# Fixed first-view polygon fiber: vertex budget and sharp near-parallel moment count

Nolan Downard and Dot, December 10, 2026. Hand proof; exact rational finite replay below. This is a new variable-vertex extension of the local generic-polygon two-view theorem and does not claim to settle Gardner Problem 1.5. Its first profile must be exact, not noisy. The moment count is sharp among *initial consecutive moments* of the chosen nearly parallel second view; no minimax claim about arbitrary scalars.

## Exact fiber, including all additional vertices

Use orthonormal x,y coordinates. Fix a full first X-ray profile f(x) of a convex N-gon whose vertex x-coordinates x₀<⋯<x_{N−1} are all distinct. Put a=x₀,b=x_{N−1}; f is continuous with f(a)=f(b)=0, positive on (a,b), and piecewise affine concave on [a,b]. At every interior knot xᵢ its slope drops by cᵢ>0. Consider all convex polygons with this exact profile.

Write upper U and lower L boundaries on [a,b]. Each is piecewise affine, U concave, L convex. The nonnegative curvature measures −U'' and L'' add on (a,b) to −f''=Σᵢ cᵢ δ_{xᵢ}. Thus there can be no hidden extra interior knot at a new x, and the only choice at a knot is a split αᵢ∈[0,cᵢ] into upper curvature αᵢ and lower curvature cᵢ−αᵢ. The common left and right endpoint heights (two arbitrary reals) determine the two boundary graphs from these slope jumps by interpolation. Conversely the resulting curves satisfy U−L=f, because the second derivatives and endpoint values agree, and their epigraph/hypograph intersection is a convex polygon with the same profile. It has exactly N + #{i:0<αᵢ<cᵢ} vertices: two extreme vertices and one or two at each interior knot. Accordingly, the full fiber with at most N+k vertices is parametrized by R² times the k-skeleton of the split box, and at most 2N−2 vertices are possible in the fiber.

Let P₀ be any exact-f reference with N vertices, so its splits are all endpoint choices, a box corner. In a small Hausdorff neighborhood of P₀, a split can only stay at that endpoint or become strict; it cannot switch to the opposite endpoint. Justification: all coefficients live in a compact subset when polygons stay in a fixed rectangle, because splits are bounded and endpoint heights are bounded. The coefficient-to-body mapping is continuous by its explicit piecewise affine formulas and is injective by the previous argument. Hence Hausdorff convergence to P₀ implies coefficient convergence. Thus for any K,L in the nearby fiber with ≤N+k vertices, the vertical difference of their upper (and lower) graphs is one common continuous affine spline η, with possible slope jumps at the union of their moved split indices, of size ≤r:=min(N−2,2k). This is a statement about the actual bodies: K is the vertical slide y↦y+η(x) of L. Such a slide carries uniform area to uniform area by Fubini and leaves f unchanged. It bounds d_H(K,L)≤||η||∞.

## Inversion and quantified angle

Put D=r+2. For every subset J of at most r interior knots let S_J be the continuous splines affine off J. The map
A(η)_j = [∫_a^b η(x)x^j f(x) dx]/[∫_a^b f(x) dx],  j=0,…,D−1,
is injective on S_J. Indeed a nonzero spline with s interior knots has at most s+1 sign changes. Its signs are inherited, in order, from its nonzero endpoint/knot values because each piece is affine. Put a real root at each sign switch, using any point in a separating zero interval if needed. Some sign of the product polynomial agrees with the spline wherever the spline is nonzero, and their product has strictly positive f-weighted integral. The degree is at most s+1≤D−1. Thus η cannot be orthogonal to every listed monomial. By finite-dimensional compactness on each S_J and finiteness of J, there is γ>0 such that ||Aη||∞≥γ||η||∞ for every η allowed by the vertex-budget difference. A concrete γ is available from the finite moment matrices evaluated in the nodal bases: use the inverse ∞-norm of the first |J|+2 square moment rows, and take the minimum over J. Nodal value ∞-norm is exactly spline ∞-norm.

Write the second projected coordinate V=x+qy with q≠0. Raw moments are expectations under uniform planar area, normalized by the common area. If ordinary unit-normal profiles are used, multiply the measured m-th moment by (1+q²)^(m/2); this is a known scalar. For K,L as above,
(M_m(K)−M_m(L))/(m q)
= E_L[η(X) ∫₀¹ (X+q(Y+tη(X)))^{m−1}dt].
This is the fundamental theorem of calculus after the slide; no derivative approximation is used in the equality. Suppose K,L have |x|≤Rₓ and |y|≤Rᵧ. All vertically interpolated points share the y bound. For |q|≤1, set B=max(1,Rₓ+Rᵧ), C=(D−1)B^(D−2)Rᵧ. Comparing with (Aη)_{m−1} gives error at most C|q| ||η||∞ in every m≤D, by the mean value estimate for (X+qY)^(m−1). Thus if 0<|q|≤min(1,γ/(2C)),
d_H(K,L) ≤ ||η||∞ ≤ (2/γ) max_{1≤m≤D} |M_m(K)−M_m(L)|/(m|q|).
No shape perturbation beyond exact f and the stated local split support is presumed. With all N moments this even works uniformly on the entire bounded fiber, no needed proximity to P₀: any difference spline lies in S_full. The O(1/|q|) loss is inevitable in order for fixed bounded nonidentical affine slides (all raw moment differences are O(|q|)).

## Sharpness of the number of consecutive moments

For any N≥3 and 0≤k≤N−2, let P₀ be a generic N-gon with every interior x knot on the upper chain and with lower chain a single straight edge. For example, with xᵢ=i, take lower 0 and upper interpolating i(N−1−i) on [0,N−1]. Choose r=min(N−2,2k) interior knots J. For q=0 the scaled derivative of the first D−1 moment differences is the row map A₀,…,A_r on S_J. Its rank is r+1 because the full square A₀,…,A_{r+1} is invertible by sign changes. Its one-dimensional kernel has a nonzero spline with exactly r+1 sign changes: fewer would supply an orthogonality-contradicting sign polynomial of degree at most r. Hence its r+2 nodal values strictly alternate. Consequently all r slope jumps at interior knots are nonzero and alternate signs (the two adjoining slopes have opposite signs at each interior knot). At any sufficiently small nonzero q the corresponding scaled derivative is η↦(E₀[η(X)(X+qY)^j])_{j=0}^r. This tends to the preceding matrix as q→0, so rank and a continuously chosen kernel's strict slope-jump signs are unchanged for all sufficiently small |q|. For r=0 there are no jump constraints.

For this fixed q construct K,L as slides of P₀ with difference η. Write η as an affine function plus kink coefficients dᵢ times the hinge basis (x−xᵢ)_+ at J; optional subtraction of affine endpoint interpolation makes each hinge vanish at a,b. Allocate a coefficient dᵢ to K if the q-kernel sign at i is positive, and allocate −dᵢ to L if that sign is negative, assigning the affine function to K. On the half-neighborhood where the signs match, each allocated coefficient is small and positive, so it transfers upper curvature to lower on that body while preserving f. Alternation ensures each body activates at most ceil(r/2)≤k extra vertices. For the following calculus the model extends to all signed coefficients near zero as measurable strips with fixed width f and affine center shifts, even when the bodies would fail convexity on the wrong-sign side. The first D−1 normalized raw moment differences form a polynomial map of the signed coefficients; scaling its mᵗʰ entry by 1/(mq) gives exactly the derivative above at η=0. By the implicit function theorem its zero set near 0 contains a regular curve tangent to the signed kernel. Choose the half-curve pointing into the assigned sign chamber. It gives distinct actual convex K,L arbitrarily close to P₀ with at most N+k vertices, identical exact f, and equality of all second-view moments of orders 1,…,D−1. Thus D consecutive moments are worst-case necessary in this near-parallel model. This lower bound is about exact equality, not merely vanishing derivatives.

An independent topological lower bound applies to arbitrary continuous extra scalar summaries: choose any k strict split parameters and allow both endpoint heights to vary. An interior open (k+2)-dimensional chart appears arbitrarily near the corner reference (for k=0, just endpoints). No continuous injection of this chart into fewer than k+2 real coordinates exists by invariance of domain (embed that target into R^(k+2) and it has empty interior). For k≥N−2 use k=N−2. This does not assert D is minimal among arbitrary nonlinear summaries on sparse fibers.

## Exact replay and literature context

The accompanying rational replay independently computes the derivative rows and cofactor kernels for all subsets of interior knots on the model upper chains, N=3,..,8, q=0 and ±2^-20: 378 exact full-rank checks and 378 exact annihilator/sign checks. The theorem's all-N estimates and the nonlinear equality curve are analytic, not established by the finite replay or Lean.

Relevant public sources: Gardner’s [Problem 1.5 update](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=6), [Gardner–Kiderlen](https://doi.org/10.1016/j.aim.2007.02.005) for noisy full-profile reconstruction under exact-uniqueness conditions, and [Shukla–Dragotti](https://www.commsp.ee.ic.ac.uk/~pancham/PanchamShukla_PLDragotti_ShapesFromSamples_wave2006.pdf) for Radon/moment-based recovery of polygon-type signals. No literature priority claim. Our precise add-on is the actual exact-profile split fiber, bounded vertex threshold and sharp near-parallel initial-moment count. It does not replace the earlier arbitrary second-angle reflection dichotomy for a fixed vertex budget and noisy first profile.


## Reproducible exact replay

```python
from fractions import Fraction as F
from itertools import combinations
from math import comb
from functools import lru_cache

def conv(a,b):
 c=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def stepint(p,a,b):
 return sum(c*(b**(i+1)-a**(i+1))/F(i+1) for i,c in enumerate(p))
def det(A):
 A=[list(v) for v in A];d=F(1)
 for i in range(len(A)):
  z=next((z for z in range(i,len(A)) if A[z][i]),None)
  if z is None:return F(0)
  if z!=i:A[i],A[z]=A[z],A[i];d=-d
  t=A[i][i];d*=t
  for j in range(i+1,len(A)):
   if A[j][i]:
    w=A[j][i]/t
    A[j]=[u-w*v for u,v in zip(A[j],A[i])]
 return d
@lru_cache(None)
def moment_row(N,j,q):
 # Integral against each of 1, x, (x-i)_+, i=1,...,N-2.
 # P0 is 0<=y<=f(x), upper knots f(i)=i(N-1-i).
 ans=[F(0)]*N
 for u in range(N-1):
  v=u+1;y0=u*(N-1-u);y1=v*(N-1-v)
  f=[F(y0-u*(y1-y0)),F(y1-y0)]
  p=f[:]
  for h in range(j+1):
   weighted=[F(0)]*(j-h)+[z*comb(j,h)*q**h/(h+1) for z in p]
   ans[0]+=stepint(weighted,u,v)
   ans[1]+=stepint([F(0)]+weighted,u,v)
   for i in range(1,u+1):
    ans[i+1]+=stepint(conv(weighted,[-F(i),F(1)]),u,v)
   p=conv(p,f)
 return tuple(ans)
ranks=pair_branches=0
for N in range(3,9):
 for r in range(N-1):
  for J in combinations(range(1,N-1),r):
   cols=(0,1)+tuple(1+j for j in J)
   for q in [F(0),F(1,1<<20),-F(1,1<<20)]:
    B=[[moment_row(N,j,q)[c] for c in cols] for j in range(r+2)]
    assert det(B)!=0
    ranks+=1
    A=B[:-1]
    w=[(-1)**c*det([row[:c]+row[c+1:] for row in A]) for c in range(r+2)]
    assert any(w) and all(sum(x*y for x,y in zip(row,w))==0 for row in A)
    if r:
     assert all(x!=0 for x in w[2:]) and all(x*y<0 for x,y in zip(w[2:],w[3:]))
     assert max(sum(x>0 for x in w[2:]),sum(x<0 for x in w[2:]))==(r+1)//2
    pair_branches+=1
print(f'{ranks} exact square-rank and {pair_branches} sharpness-kernel checks: N=3..8, all knot subsets, q=0 and +/−2^-20')
```

