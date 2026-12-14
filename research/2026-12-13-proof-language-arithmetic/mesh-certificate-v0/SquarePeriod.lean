import Init
import Init.Omega
set_option autoImplicit false

namespace SquarePeriod
abbrev Pt := Int × Int
abbrev Fraction := Pt × Int
def turn (a : Pt) : Pt := (-a.2,a.1)
def atEdge (a b : Pt) : Fraction :=
  let x := a.1+b.1
  let y := a.2+b.2
  let u := b.1-a.1
  let v := b.2-a.2
  ((2*(u*x+v*y),2*(v*x-u*y)),x*x+y*y)

theorem rotate_edge (a b : Pt) : atEdge (turn a) (turn b)=atEdge a b := by
  unfold atEdge turn
  simp only [Prod.fst,Prod.snd]
  have s : -a.2 + -b.2 = -(a.2+b.2) := by omega
  have t : -b.2 - -a.2 = -(b.2-a.2) := by omega
  rw [s,t]
  simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have e : (b.2-a.2)*(a.2+b.2)+(b.1-a.1)*(a.1+b.1) =
      (b.1-a.1)*(a.1+b.1)+(b.2-a.2)*(a.2+b.2) := Int.add_comm _ _
  rw [e]
  have f : -(b.1-a.1)*(a.2+b.2) - (-(b.2-a.2)*(a.1+b.1)) =
      (b.2-a.2)*(a.1+b.1)-(b.1-a.1)*(a.2+b.2) := by
    simp only [Int.neg_mul]
    omega
  simp only [Int.neg_mul] at f
  rw [f,Int.add_comm ((a.2+b.2)*(a.2+b.2))]

def ordinate (n i : Int) : Int := 2*i+1-n
def numerator (n i : Int) : Pt := (2*ordinate n i, 2*n)
def denominator (n i : Int) : Int := n*n+ordinate n i*ordinate n i

-- i-th midpoint on the CCW right side of the unit square, all
-- coordinates multiplied by n. The reported scale is four times
-- the smaller scale, and both numerator coordinates scale by four.
theorem square_sample (n i : Int) :
    atEdge (n,2*i-n) (n,2*i+2-n) =
      ((4*(numerator n i).1, 4*(numerator n i).2),4*denominator n i) := by
  unfold atEdge numerator denominator ordinate
  simp only [Prod.fst,Prod.snd]
  have x : n+n=2*n := by omega
  have y : 2*i-n+(2*i+2-n)=2*(2*i+1-n) := by omega
  have u : n-n=0 := by omega
  have v : (2*i+2-n)-(2*i-n)=2 := by omega
  rw [x,y,u,v]
  simp only [Int.zero_mul,Int.zero_add,Int.sub_zero]
  have dd (a b : Int) : (2*a)*(2*b)=4*(a*b) := by
    have e : (2:Int)*2=4 := rfl
    rw [←e]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  apply Prod.ext
  · apply Prod.ext
    · change 2*(2*(2*(2*i+1-n)))=4*(2*(2*i+1-n))
      rw [←Int.mul_assoc]
      rfl
    · change 2*(2*(2*n))=4*(2*n)
      rw [←Int.mul_assoc]
      rfl
  · change (2*n)*(2*n)+(2*(2*i+1-n))*(2*(2*i+1-n))=
      4*(n*n+(2*i+1-n)*(2*i+1-n))
    rw [dd,dd,Int.mul_add]

theorem mirrored (n i : Int) :
    ordinate n (n-1-i)= -ordinate n i := by
  unfold ordinate
  omega

theorem reflected_receipt (n i : Int) :
    numerator n (n-1-i)=(-(numerator n i).1,(numerator n i).2) ∧
      denominator n (n-1-i)=denominator n i := by
  unfold numerator denominator
  rw [mirrored]
  simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg]
  exact ⟨True.intro,True.intro⟩

theorem real_nonzero_square (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))

theorem sample_band (n i : Int) (hn : 0<n) (hi : 0≤i) (ht : i<n) :
    0<denominator n i ∧ denominator n i≤n*(numerator n i).2 ∧
      n*(numerator n i).2≤2*denominator n i := by
  let y := ordinate n i
  have l : -n≤y := by unfold y ordinate; omega
  have u : y≤n := by unfold y ordinate; omega
  have yn := real_nonzero_square y
  have nn := Int.mul_pos hn hn
  have sq : y*y≤n*n := by
    by_cases hy : 0≤y
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right u hy)
        (Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt hn))
    · have v : -y≤n := by omega
      have w : 0≤-y := by omega
      have e := Int.le_trans (Int.mul_le_mul_of_nonneg_right v w)
        (Int.mul_le_mul_of_nonneg_left v (Int.le_of_lt hn))
      simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using e
  change 0<n*n+y*y ∧ n*n+y*y≤n*(2*n) ∧ n*(2*n)≤2*(n*n+y*y)
  rw [←Int.mul_assoc,Int.mul_comm n 2,Int.mul_assoc]
  constructor
  · omega
  · constructor <;> omega

-- For parameters s/d,t/d, this is the cleared squared numerator of
-- the difference of responses (parameter+i)/(1+parameter^2).
-- It is exactly a simple product; no derivative or limit is used.
theorem response_difference_sq (d s t : Int) :
    let x := (t-s)*(d*d-s*t)
    let y := (s-t)*(d*s+d*t)
    x*x+y*y = ((t-s)*(t-s))*((d*d+s*s)*(d*d+t*t)) := by
  dsimp only
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem cross_response (d s t : Int) :
    let ds := d*d+s*s
    let dt := d*d+t*t
    (t*d*ds-s*d*dt,d*d*ds-d*d*dt) =
      (d*((t-s)*(d*d-s*t)),d*((s-t)*(d*s+d*t))) := by
  dsimp only
  apply Prod.ext <;>
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

#print axioms cross_response
#print axioms response_difference_sq
#print axioms rotate_edge
#print axioms square_sample
#print axioms reflected_receipt
#print axioms sample_band
end SquarePeriod

/-!
# The square period: exact finite reduction and six-lane audit

This is the canonical counterclockwise centered square. The Lean declarations
check arbitrary integer sample indices, not a selected numerical example.
Quarter turns preserve the exact reciprocal-increment receipt. Reflection of
the right-edge sample changes the sign of its real numerator and preserves the
imaginary numerator and denominator. Each imaginary sample is positive, with
a direct interval after its denominator is cleared. The two rational response
differences have exact polynomial numerators and a squared norm factorization.
They provide the Lipschitz-one comparison of individual rational response
samples after decoding the shared scale. No logarithm, trigonometry,
completed integral, or assumed value of pi enters these identities.

For the whole square, sum the reflected pairs before merging the sides:
the real receipt cancels and the imaginary receipt is four copies of the
real rational-mesh integral of reciprocal one-plus-square from minus one
to one. This finite-sum and Cauchy-cut assembly remains hand work here.
Call the resulting positive imaginary coefficient the period. Rational
octile comparisons put it strictly between six and seven. Its ordinary
geometric identification with twice pi uses a separate rational
quarter-circle polygon-length argument; it is not assumed by the checker.

Six-lane route, with the mathematical assembly clearly separate:
1. Root: the exact Gaussian rotation, reflection, sample guard and response
   difference have been kernel checked.
2. Fan lane: cut an arbitrary rational polygon into oriented fan triangles,
   with a rational apex avoiding finitely many forbidden lines. For a
   triangle enclosing the pole, four rational half-plane clips dissect
   the region outside a smaller centered square into guarded triangles.
3. Sector lane: split by the coordinate axes and project radially onto
   the rational diamond. Opposite radial edges cancel. A single integer
   multiplicity survives around the diamond (after matching intervals).
   The resulting rational contour-chain quotient is generated by one loop;
   the ray crossing test witnesses that no nonzero multiple is trivial.
4. Cauchy lane: define the one-dimensional period as agreement of all
   sufficiently fine tagged grids, by a rational modulus and sparse
   overlay. No predetermined sequence of meshes or prior pi is required.
5. Primitive lane: a fixed-anchor Cayley ratio gives finite odd-power
   endpoint expressions and a geometric remainder on a guarded sector.
   This constructs local logarithmic behavior rather than treating a
   logarithm as assumed. A rational/algebraic exact primitive is impossible
   in characteristic zero even locally (formal Laurent/trace obstruction).
6. Audit lane: for any oriented additive valuation zero on all pole-free
   filled triangles, rational polygon values are the winding integer
   applied to its value on one centered square or diamond. The
   normalization is independent data. Pole-crossing edges are excluded;
   splitting reports at non-dyadic points needs an exact edge-additivity
   theorem or the common-refinement comparison, not equality of unrelated
   finite midpoint grids. The half-open winding test is needed at vertices.

The six-lane reduction to one period is a hand result, conditional on the
rational contour convergence and filled-triangle zero theorems stated
above. It should not be labeled a Lean-checked arbitrary-polygon period
formula. Next native join: the actual rational midpoint sums and common
refinements as a Cauchy name, or the purely finite rational fan/diamond
equivalence separately. The fan and square have different roles; no
contour error estimate is used just to count crossings.
-/
