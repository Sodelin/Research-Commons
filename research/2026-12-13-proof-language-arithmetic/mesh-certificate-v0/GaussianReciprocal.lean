import Init
import Init.Omega
set_option autoImplicit false

namespace GaussianCleared
abbrev G := Int × Int
def add (z h : G) : G := (z.1+h.1,z.2+h.2)
def sub (z h : G) : G := (z.1-h.1,z.2-h.2)
def neg (z : G) : G := (-z.1,-z.2)
def mul (z w : G) : G := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def conj (z : G) : G := (z.1,-z.2)
def normSq (z : G) : Int := z.1*z.1+z.2*z.2
def dot (z h : G) : Int := z.1*h.1+z.2*h.2
def det (z h : G) : Int := z.1*h.2-z.2*h.1

theorem nonneg (z : G) : 0≤normSq z := by
  unfold normSq
  have sq (a : Int) : 0≤a*a := by
    by_cases h : 0≤a
    · exact Int.mul_nonneg h h
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  exact Int.add_nonneg (sq _) (sq _)

theorem inv_exact (z : G) : mul z (conj z) = (normSq z,0) := by
  unfold mul conj normSq
  simp only [Int.mul_neg, Int.neg_mul, Int.sub_neg]
  congr 1
  rw [Int.mul_comm z.2 z.1]
  omega

theorem norm_mul (z w : G) : normSq (mul z w) = normSq z*normSq w := by
  simp only [normSq,mul,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem lagrange (z h : G) :
    dot z h*dot z h+det z h*det z h=normSq z*normSq h := by
  simp only [dot,det,normSq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem anchor_near (z h : G) (small : 4*normSq h≤normSq z) :
    normSq z≤4*normSq (add z h) := by
  have nn := nonneg (add (add z h) h)
  have identity : normSq z + normSq (add (add z h) h) =
      (normSq (add z h) + normSq (add z h))+(normSq h+normSq h) := by
    simp only [normSq,add,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,
      Int.mul_assoc]
    omega
  omega

theorem slope_numerator (z h : G) : sub (neg z) (neg (add z h)) = h := by
  rcases h with ⟨a,b⟩
  apply Prod.ext <;> simp only [sub,neg,add] <;> omega

theorem difference_numerator (z h : G) : sub z (add z h) = neg h := by
  apply Prod.ext <;> simp only [sub,neg,add] <;> omega

-- The squared norm of the common Gaussian denominator z*z*(z+h).
def denominatorSq (z h : G) : Int := normSq (mul (mul z z) (add z h))

theorem denominatorSq_exact (z h : G) :
    denominatorSq z h = (normSq z*normSq z)*normSq (add z h) := by
  unfold denominatorSq
  rw [norm_mul, norm_mul]

theorem denominator_guard (z h : G) (positive : 0<normSq z)
    (small : 4*normSq h ≤ normSq z) :
    0 < denominatorSq z h ∧
    (normSq z*normSq z)*normSq z≤4*denominatorSq z h := by
  rw [denominatorSq_exact]
  have factor := Int.mul_pos positive positive
  have localP := anchor_near z h small
  have nz : 0<normSq (add z h) := by omega
  have e := Int.mul_le_mul_of_nonneg_left localP (Int.le_of_lt factor)
  refine ⟨Int.mul_pos factor nz, ?_⟩
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using e

-- For z/d and h/d at a common integer scale, the squared ratio error has
-- numerator d^4 N(h) and denominator denominatorSq z h.
-- A supplied squared rational tolerance u/v is met by exact comparisons.
theorem all_direction_check (z h : G) (d u v : Int)
    (hu : 0≤u) (hz : 0<normSq z) (small : 4*normSq h≤normSq z)
    (budget : v*((d*d)*(d*d))*4*normSq h ≤ u*((normSq z*normSq z)*normSq z)) :
    0<denominatorSq z h ∧
      v*((d*d)*(d*d))*normSq h ≤ u*denominatorSq z h := by
  obtain ⟨hp,lower⟩ := denominator_guard z h hz small
  refine ⟨hp,?_⟩
  have scaled := Int.mul_le_mul_of_nonneg_left lower hu
  have re : v * (d*d*(d*d)) * 4 * normSq h = 4*(v*((d*d)*(d*d))*normSq h) := by
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have re' : u*(4*denominatorSq z h) = 4*(u*denominatorSq z h) := by
    rw [Int.mul_left_comm]
  have chain' := Int.le_trans budget scaled
  rw [re,re'] at chain'
  omega

def scale (d : Int) (z : G) : G := (d*z.1,d*z.2)

-- Difference of the two explicit conjugate/norm encodings, with the
-- common positive *real* denominator N(z) N(w). This is the name-transfer
-- identity before division; no continuity of reciprocal enters it.
theorem inverse_cross (z w : G) :
    sub (scale (normSq w) (conj z)) (scale (normSq z) (conj w)) =
      mul (conj (mul z w)) (sub w z) := by
  apply Prod.ext <;>
    simp only [sub, scale, normSq, conj, mul, Int.mul_neg, Int.neg_mul,
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm, Int.neg_sub, Int.neg_neg] <;> omega

theorem inverse_cross_norm (z w : G) :
    normSq (sub (scale (normSq w) (conj z)) (scale (normSq z) (conj w))) =
      (normSq z*normSq w)*normSq (sub w z) := by
  rw [inverse_cross,norm_mul]
  have hc (x : G) : normSq (conj x) = normSq x := by
    simp only [normSq,conj,Int.mul_neg,Int.neg_mul,Int.neg_neg]
  rw [hc,norm_mul]

#print axioms inverse_cross_norm
#print axioms inv_exact
#print axioms lagrange
#print axioms slope_numerator
#print axioms denominator_guard
#print axioms all_direction_check
end GaussianCleared

/-!
## Six-lane scope and the real-pair bridge

The Lean window checks the integer core for Gaussian rationals with arbitrary
common scaling. Decode an integer pair with positive scale d as coordinatewise
division by d. The algebra below explains that decoding and the analytic bridge;
Lean has not yet checked a Mathlib `HasDerivAt` theorem or a Cauchy completion.

1. Root, Lean: conjugate/norm multiplication gives an exact inverse numerator.
   A perturbation with squared size at most a quarter of the anchor's squared
   size keeps the new squared magnitude at least a quarter of the old one.
   No direction is singled out. For a nonzero perturbation the secant of the
   reciprocal has numerator negative one and denominator z(z+h); the predicted
   slope has numerator negative one and denominator z squared. At common
   denominator z squared times (z+h), their difference has numerator h.
   `all_direction_check` verifies the cleared squared-error bound. Require
   positive d and positive v when interpreting u/v as a squared tolerance.
   The cleared inequality is valid without those extra interpretation premises.
   `inverse_cross_norm` supplies the exact tail comparison for two inverses.

2. Algebra lane, hand: the same pair calculation works over any ordered field,
   in particular over any already-constructed real field, without an appeal
   to density or any calculus theorem. Near a nonzero anchor, the squared
   secant error is at most four times the step's squared magnitude divided by
   the cube of the anchor's squared magnitude. Given a positive tolerance,
   choose the step small enough for both that bound and the quarter guard.
   This is the arbitrary-real-direction derivative argument on paper.
   Lagrange's identity strengthens the radial guard without square roots.

3. Guards lane, hand: at relative radius r<1, the best quadratic remainder
   coefficient is one divided by (1-r) times the cube of the anchor magnitude.
   Moving straight toward zero attains it. The exact guard actually depends
   on the product of endpoint norm factors, not the intervening path. Uniform
   absolute constants at anchors arbitrarily close to zero are impossible.

4. Named-real lane, hand: one rational anchor with error smaller than its
   magnitude gives positive separation on the tail. For separated samples,
   the difference of their reciprocals is the difference of the samples
   divided by the product of their magnitudes. This supplies a tail modulus
   and respects equivalent names; multiplication gives one on every guarded
   sample. Conversely a Cauchy-named inverse has a bounded tail, which forces
   the original name apart from zero. For Gaussian pairs invert the squared
   norm and multiply by the conjugate. Constructively require a separation
   witness rather than a bare negation of equality. Under classical real
   arithmetic nonzero suffices. No universal zero test for computable names.

5. Transfer lane, hand: the finite resolvent identity extends to polynomial
   quotients and to arbitrary order by finite geometric telescoping. Over a
   noncommutative ring the order of factors matters; invertibility and
   inverse-norm bounds are separate. Split-complex pairs can use the identity
   channel by channel with both denominator channels separated from zero.
   A general quadratic norm remainder does NOT imply split-complex secant
   convergence: a nearly zero-divisor increment can amplify the quotient.

6. Adversarial and contour lane, hand: a shrinking parabolic bump passes every
   fixed-ray derivative check yet fails a curved approach. The uniform
   bound in step 2 prevents exactly this failure. The next contour target
   is zero circulation on one guarded triangle. Finite Taylor receipts,
   triangular midpoint refinement, and internal-edge cancellation are enough
   if segment sums and the uniform error bound are supplied. No contour
   theorem, analytic continuation, or full Cauchy formula is claimed here.
-/
