# Three plus three: formal statements and the twin cross-gap audit

December 9, 2026. Six independent lanes: three on [Chang–Verwee](https://arxiv.org/html/2610.10026v2#S9), three on the twin route. Hand mathematics and an exact executable finite calculation; no Lean kernel receipt.

## P1: separate finite orthogonality from prime sampling
1. **A.** Lean target: for s>0, z : Fin s → Fin s → ℂ, f : Fin s → ℂ and e(a)=Σ_j z(a,j)f(j)/s, assume Σ_a conj(z(a,j)) z(a,k)=if j=k then s else 0. Show Σ_a Complex.normSq(e(a))=(Σ_j Complex.normSq(f(j)))/s. Expand conjugate products and commute finite sums; supply the Fourier instance separately by a geometric sum.
2. **B.** For any A⊆Fin s and t>0, t² times the number of a∈A with |e(a)|≥t is at most (Σ_j |f(j)|²)/s. Relative to twist RMS the resulting reduced-class RMS upper bound has factor 1/√φ(s), not exactly 1/√s. At s=1 there is no gain. If f may depend on a, choose f_a(j)=conj(z(a,j)) for Fourier characters: e(a)=1 throughout, so the gain fails.
3. **C.** In the previous fixed-generator sparse framework, when M<X^ρ=Q and M=X^(c+o(1)), the first typical-residue budget becomes 2L(c−k/2+τ)+Lρ+(L−1)(ρ−c)_+<1; the second remains c−k/2+τ+ρ/2<5/24. Still discrepancy against observed progression mass, not a PNT. Formalize the finite identities without claiming that Lean verified prime sampling.

## P2: sliced carry certificates and a stronger certified exponent
4. **A.** Kernel targets: closure of the explicit reachable nonzero carry graph; exact finite caps; and a separate generic domination lemma. For a graph with pairs (target,d,e), each stage counts the continuation weights for either bit and takes the maximum. Path histories prescribing a target residue select one bit only, so their counts are dominated by this recurrence by induction. Homogeneity follows from multiplication commuting with finite sums and max.
5. **B.** Exact BigInt replay of the [prior certificate](https://github.com/Sodelin/Research-Commons/blob/e01128cc4eb5e14569f918b8516f66f4859cd7a4/research/2026-12-09-focused-1315-residue-slices-and-factor-determinant/README.md), changing only the weights/accumulation to BigInt and using 160 backward steps, gave orientation caps 8769009823985417509222108996297698117935595257853, 9743344248872686121357898884775220131039550286503, 11083054083092680463044609981431812899057488450898. The 160-pair block preserves orientation. Let B be the largest displayed cap. The exact integer comparison (B·100^160)^8·2^1120 < 373^1280 yields log₂((β²/2)/B^(1/160))>7/8, since β²/2=2+√3>373/100. By the prior sibling-slice hand argument this certifies a 7/8 Hölder exponent for the a=2 local integer-model density; no sharpness or prime law.
6. **C.** The appendix is an uncompiled Lean draft for the finite 4- and 20-pair core. It does not verify the real/p-adic graph inclusion or the measure argument. First check the finite declarations in an approved Lean environment; if reduction is costly, check staged arrays rather than substituting a diagnostic for a proof.

## P3: state minimization before rank conversion
7. **A.** Lean targets over Nat and Int: alt(0)=0, alt(u)=(u mod 2)−alt(u/2) for positive u; legal(u) iff its trailing run of 1s has even length. If b is the least index ≥J of the sign parity of e, define greedy(J,e)=2^b(4^|e|−1)/3. It is the minimum w satisfying 2^J∣w and alt(w)=e. Remove opposite-sign pairs, then move each remaining 1 to the earliest available bit of the right parity.
8. **B.** With Q=2^(m+1), U=2^j, integer z, a(z)=ε(z0−z) mod U, d(z)=t+Qz−alt(a(z)), show d(z+1)−d(z)≥Q−2>0. In ordinary classes legality is a low-word property; the nearest legal z to the crossing on each sign gives at most two candidates. For a=U−1 the minimal guard gives U−1+greedy(j+1,d) when j is even, or 2U−1+greedy(j+2,d+1) when odd. The pinned arithmetic progression supplies at most two more.
9. **C.** State the final theorem as minimum over all legal binary u satisfying Q(u mod U)+ε alt(u)≡ε(t+Qz0) mod QU. Identify z uniquely by (alt(u)−t)/Q, then prove separately the rank conversion n=C+(Qu+ε alt(u))/3. This avoids mixing the digit optimizer with the canonical-language theorem. The prior case replay is not the formal proof.

## Twin 1: sharpness of the integer relaxation
10. **A.** At z=X^(1/3), choose odd H≤min(A,z/4), even K coprime to H in [XH/(64z²),XH/(32z²)] and odd a∈[z,2z] with aK≡1 mod H. Then c=(aK−1)/H is odd; put b=a+2H,d=c+2K. For large X these are ordered a<b≤c<d, each ≥z, and ad−bc=2 with midpoint ≤X.
11. **B.** Complete periods give ≫(X/z²)φ(H) choices of K and ≫z/H choices of a. The average of φ(H)/H over odd H is bounded below, by expanding its Möbius divisor sum. Thus there are ≫XA/z representations for 1≤A≤z (using monotonicity above z/4). Per center the divisor function bounds multiplicity by X^o(1).
12. **C.** This matches the elementary small-cross-gap upper bound in its power of X without primality. In particular a power gain must use new prime information, not just the determinant, order and oddness.

## Twin 2: four forms work only on long fibers
13. **A.** For fixed H,K and orientation, parametrize a=a₀+Ht,c=c₀+Kt, with b=a+2H,d=c+2K. The only exceptional primes for four distinct roots divide 2HK(4H²K²−1), by the six pairwise resultants and slopes; away from 2,3 even exceptional primes retain at least two roots. For a polynomial-size lower factor threshold and a t interval L≥X^η, a [Selberg upper sieve](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/) gives O_η(L(loglog X)^C/log⁴ X), from the finite exceptional Euler factors and standard divisor remainder at a sufficiently small fixed-power sieve cutoff.
14. **B.** The positive-product interval has length O(1+√(X/HK)), from the quadratic growth with coefficient HK (also L≪1+X/[z(H+K)]). Thus L≥X^η already forces HK≪X^(1−2η). Summing √(X/HK) over that product range gives O(X^(1−η)log X) even before primality, by the elementary divisor sum.
15. **C.** The long-fiber log saving is genuine but acts on a region already power-negligible on the target scale. It cannot be extrapolated to short and even singleton fibers. An aggregate estimate across those fibers is the relevant missing result.

## Twin 3: the sign and an actual one-log gain
16. **A.** With total N and semiprime-arm marginals G₋,G₊ on the same screened set, PP=N−G₋−G₊+SS and SS−PP=G₋+G₊−N. An upper bound on SS is on the wrong side of the first identity to lower-bound PP from these marginals. It could help in a different route, e.g. PP≥N−U_mixed−U_SS, given an independent mixed upper bound.
17. **B.** For true SS and fixed a,H, the equation fixes c to one residue modulo prime a, with c≤(X+1)/a. Summing O(1+X/a²) over primes z≤a≤√(X+1), then H≤A, gives O(A(X/(z log z)+√X/log X)). At z=X^(1/3) that makes A=o(z/log X) negligible on X/log² X, one log wider than the primality-free result.
18. **C.** Removing a certified SS band is safe for a pure existence argument on the remaining set; the remaining signed score must still be independently certified. Restoring the band adds its SS count to SS−PP. This answers which estimate the gap rule improves and why the lower-bound bottleneck survives.

19. **Overview.** P1–P3 now have distinct finite/formal obligations. The twin results give a sharp integer control, a log gain from one prime condition, and an explicit limit on what a per-fiber sieve can cover.
20. **Next.** Kernel-check the finite P2 component in a verified environment and formalize the P3 greedy/monotone lemmas before linking the full first-hit theorem. On twins, don't count ever longer determinant fibers; seek an estimate that aggregates short fibers or controls the mixed class with a comparison that has the right sign.

## Appendix: finite P2 Lean draft, not compiled

```lean
import Lean
namespace P2.SlicedA2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
structure St where
  u : Int
  v : Int
  p : Nat
  q : Nat
  deriving BEq, DecidableEq
def states : List St := [
  ⟨-5, 0, 1, 1⟩,
  ⟨-4, 0, 1, 1⟩,
  ⟨-3, 0, 1, 1⟩,
  ⟨-2, 0, 1, 1⟩,
  ⟨-1, 0, 1, 1⟩,
  ⟨0, 0, 1, 1⟩,
  ⟨1, 0, 1, 1⟩,
  ⟨2, 0, 1, 1⟩,
  ⟨3, 0, 1, 1⟩,
  ⟨4, 0, 1, 1⟩,
  ⟨5, 0, 1, 1⟩,
  ⟨4, -2, 0, 0⟩,
  ⟨3, -2, 0, 0⟩,
  ⟨2, -1, 0, 0⟩,
  ⟨3, -1, 0, 0⟩,
  ⟨1, -1, 0, 0⟩,
  ⟨0, 0, 0, 0⟩,
  ⟨1, 0, 0, 0⟩,
  ⟨-1, 0, 0, 0⟩,
  ⟨-2, 1, 0, 0⟩,
  ⟨-1, 1, 0, 0⟩,
  ⟨-3, 1, 0, 0⟩,
  ⟨-4, 2, 0, 0⟩,
  ⟨-3, 2, 0, 0⟩,
  ⟨-4, 2, 0, 1⟩,
  ⟨-1, 1, 0, 1⟩,
  ⟨-4, 1, 0, 0⟩,
  ⟨-2, 1, 0, 1⟩,
  ⟨-4, 1, 1, 0⟩,
  ⟨-3, 1, 1, 1⟩,
  ⟨2, 0, 0, 1⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨-2, 0, 1, 0⟩,
  ⟨-1, 0, 1, 0⟩,
  ⟨4, -1, 0, 0⟩,
  ⟨4, -1, 0, 1⟩,
  ⟨1, -1, 1, 0⟩,
  ⟨2, -1, 1, 0⟩,
  ⟨3, -1, 1, 1⟩,
  ⟨4, -2, 1, 0⟩,
  ⟨3, -2, 1, 0⟩,
  ⟨-3, 1, 1, 0⟩,
  ⟨3, -1, 0, 1⟩,
  ⟨-3, 2, 0, 1⟩]
def sgn (x : Int) : Int := if x < 0 then -1 else if x = 0 then 0 else 1
def sg0 (x y : Int) : Int :=
  if x = 0 then sgn y else if y = 0 ∨ sgn x = sgn y then sgn x
  else sgn x * sgn (x*x - 12*y*y)
def qle (u v : Int) : Bool := decide (sg0 (2*u+2*v) v ≤ 0)
def bound1 (u v t : Int) : Bool :=
  qle (t*(-2*u-6*v)-4) (t*(u+2*v)) &&
  (qle (t*u-5) (t*v) || qle (t*(2*v-u)) (t*(u+v)-2))
def bound (u v : Int) : Bool := bound1 u v 1 && bound1 u v (-1)
def nz (s : St) : Bool := (s.u != 0) || (s.v != 0)
def edges (s : St) : List (St × Nat) :=
  if s.u % 2 != 0 then [] else
  (List.range (3 - s.p)).flatMap fun d =>
    (List.range (3 - s.q)).filterMap fun e =>
      let u' := s.v-s.u/2-(d : Int)+(e : Int)
      let v' := s.u/2
      if bound u' v' then some (⟨u',v',if d>1 then 1 else 0,if e>1 then 1 else 0⟩,d)
      else none
def goodGraph : Bool := states.all fun s => (edges s).all fun p =>
  (states.any fun t => t == p.1) && (!(nz s) || nz p.1)
def pairs (s : St) : List (St × (Nat × Nat)) :=
  if !(nz s) then [] else (edges s).flatMap fun p =>
    (edges p.1).map fun q => (q.1,(p.2,q.2))
def get (v : List (St × Nat)) (s : St) : Nat :=
  match v.find? (fun p => p.1 == s) with
  | some p => p.2
  | none => 0
def bit (o k d e : Nat) : Nat :=
  if o = 0 then d%2 else (((k+o-1)%2)*d+e)%2
def tab (o k : Nat) : Nat → List (St × Nat)
  | 0 => states.map fun s => (s,if nz s then 1 else 0)
  | n+1 =>
      let w := tab o (k+1) n
      states.map fun s =>
        let total (b : Nat) := ((pairs s).map fun p =>
          if bit o k p.2.1 p.2.2 = b then get w p.1 else 0).sum
        (s,max (total 0) (total 1))
def cap (o n : Nat) : Nat := (tab o 0 n).foldl (fun v p => max v p.2) 0
#eval (goodGraph, [cap 0 4,cap 1 4,cap 2 4], [cap 0 20,cap 1 20,cap 2 20])
example : goodGraph = true := by decide
example : [cap 0 4,cap 1 4,cap 2 4] = [93,103,118] := by decide
example : [cap 0 20,cap 1 20,cap 2 20] = [6291453,6990503,7951698] := by decide
end P2.SlicedA2
```
