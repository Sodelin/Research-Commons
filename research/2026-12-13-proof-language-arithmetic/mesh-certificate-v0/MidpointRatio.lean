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

def twice (z : G) : G := add z z
def port (a b : G) : G := add a b
def jump (a b : G) : G := twice (sub b a)

-- Keep the Gaussian numerator and its strictly positive *integer* scale.
def edge (a b : G) : G × Int :=
  (mul (jump a b) (conj (port a b)), normSq (port a b))

theorem edge_reverse (a b : G) :
    (edge b a).1=neg (edge a b).1 ∧ (edge b a).2=(edge a b).2 := by
  have p : port b a=port a b := by
    apply Prod.ext <;> simp [port,add,Int.add_comm]
  change mul (jump b a) (conj (port b a))=neg (mul (jump a b) (conj (port a b))) ∧
    normSq (port b a)=normSq (port a b)
  rw [p]
  refine ⟨?_, rfl⟩
  apply Prod.ext <;>
    simp only [mul,jump,twice,add,sub,neg,conj,Int.add_mul,Int.sub_mul] <;> omega

-- Clearing the three Gaussian midpoint denominators on a whole triangle
-- gives a single cubic, not just a sum whose pieces must be bounded.
def faceNumerator (a b c : G) : G :=
  add (add (mul (jump a b) (mul (port b c) (port c a)))
           (mul (jump b c) (mul (port c a) (port a b))))
           (mul (jump c a) (mul (port a b) (port b c)))

def faceDenominator (a b c : G) : G := mul (mul (port a b) (port b c)) (port c a)

theorem face_factor (a b c : G) :
    faceNumerator a b c = twice (mul (mul (sub a b) (sub b c)) (sub c a)) := by
  apply Prod.ext <;>
    simp only [faceNumerator,port,jump,twice,add,sub,mul,Int.add_mul,Int.mul_add,
      Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

theorem twice_norm (z : G) : normSq (twice z) = 4*normSq z := by
  have k : (4:Int)*normSq z = normSq z+normSq z+normSq z+normSq z := by omega
  rw [k]
  simp only [twice,add,normSq,Int.add_mul,Int.mul_add]
  omega

theorem face_norm (a b c : G) :
    normSq (faceNumerator a b c) =
      4*((normSq (sub a b)*normSq (sub b c))*normSq (sub c a)) := by
  rw [face_factor, twice_norm, norm_mul, norm_mul]

theorem face_den_norm (a b c : G) :
    normSq (faceDenominator a b c) =
      (normSq (port a b)*normSq (port b c))*normSq (port c a) := by
  unfold faceDenominator
  rw [norm_mul,norm_mul]

theorem face_check (a b c : G) (k l : Int)
    (ab : 0<normSq (port a b)) (bc : 0<normSq (port b c)) (ca : 0<normSq (port c a)) :
    0<normSq (faceDenominator a b c) ∧
    (l*l*normSq (faceNumerator a b c)≤k*k*normSq (faceDenominator a b c)
    ↔ l*l*(4*((normSq (sub a b)*normSq (sub b c))*normSq (sub c a))) ≤
      k*k*((normSq (port a b)*normSq (port b c))*normSq (port c a))) := by
  rw [face_norm,face_den_norm]
  exact ⟨Int.mul_pos (Int.mul_pos ab bc) ca,Iff.rfl⟩

-- Cleared bisection error for
-- h/(m-h) + h/(m+h) - (2h)/m, half the actual edge increment.
theorem one_split_factor (m h : G) :
    sub (mul h (mul m (add (add m h) (sub m h))))
        (mul (twice h) (mul (sub m h) (add m h))) =
      twice (mul (mul h h) h) := by
  apply Prod.ext <;>
    simp only [twice,add,sub,mul,Int.add_mul,Int.mul_add,
      Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

-- Carry a signed linear read across any displayed convex numerator.
-- Positive barycentric weights are provided by the geometric construction.
theorem barycentric_read (u a b c : G) (x y z k : Int)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (ha : k≤dot u a) (hb : k≤dot u b) (hc : k≤dot u c) :
    (x+y+z)*k≤dot u (x*a.1+y*b.1+z*c.1,x*a.2+y*b.2+z*c.2) := by
  have l := Int.mul_le_mul_of_nonneg_left ha hx
  have m := Int.mul_le_mul_of_nonneg_left hb hy
  have r := Int.mul_le_mul_of_nonneg_left hc hz
  have eq : dot u (x*a.1+y*b.1+z*c.1,x*a.2+y*b.2+z*c.2) =
      x*dot u a+y*dot u b+z*dot u c := by
    simp only [dot,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  rw [eq,Int.add_mul,Int.add_mul]
  omega

#print axioms barycentric_read
#print axioms one_split_factor
#print axioms edge_reverse
#print axioms face_factor
#print axioms face_norm
#print axioms face_check
end GaussianCleared

/-!
## Six-lane audit of actual reciprocal midpoint receipts

Translate the pole to the origin. Place any three rational vertices on a
single positive coordinate scale; its magnitude cancels in each edge
receipt. The integer-pair numerator and its scale describe a ratio.
Interpret the squared comparison with a nonnegative tolerance numerator
and positive tolerance denominator; not every arbitrary fraction describes
a nonnegative bound. All Gaussian denominator ports used must be nonzero.

* Root (kernel): reverse one edge by keeping its real scale and negating
  the numerator. Clearing the three Gaussian midpoint denominators
  factors the face into a single cubic. One split of an edge also has an
  exact cubic difference after clearing its three midpoint ports. The
  checked barycentric read test carries a separating half-plane through
  any supplied nonnegative weights. The displayed equalities are direct
  polynomial calculations, with no induction over depth.
* Exact port lane (hand): the shared midpoint port times edge value equals
  twice the directed jump. Around any closed polygon, the product of the
  shifted receipts with positive sign equals the product with negative
  sign, by reindexing vertices. For three edges this says the sum is minus
  one quarter of their product. This is a finite relation, not zero
  circulation for arbitrary coarse polygons.
* Guard and rate lane (hand): a rational separating line for the filled
  triangle (when available) gives one positive distance margin at every
  generated midpoint. The cubic of each child decreases by a factor of
  eight, and four children are produced, so the outer contour midpoint sums
  tend to zero. On any guarded boundary, even one enclosing the pole, the
  local edge-refinement formula gives a tail budget at level n of the sum of
  original edge lengths cubed divided by twelve times the margin cubed
  and four to the n. The latter bound alone does not identify the limit.
* Gaussian arithmetic lane (hand): a squared budget for a face is its cubic
  norm comparison in the source above. The denominator margin can come from
  the signed vertex dot tests; dot-squared plus determinant-squared equals
  the product of squared norms. No coordinatewise division or square root
  is needed for these comparisons.
* Source-language lane (hand): common scales for finitely many inputs can
  be constructed by nested subdivisions/copies, without selecting reduced
  fractions or materializing every unit. A common scale for ALL refinement
  levels is not assumed. A finite-copy operation with its two distributive
  laws is a computational realization of multiplication; writing it in
  copy notation does not prove those laws or eliminate their content.
  On arbitrary additive carriers, torsion can defeat uniqueness and lack
  of divisibility can defeat existence. An explicit witness or added
  fraction objects avoid guessing new quotients.
* Adversarial lane (hand): separately approximated seams can yield a
  non-disappearing total defect even when each mismatch shrinks. Use one
  shared oriented receipt, or a bound on the total adverse discrepancy.
  A boundary-only denominator guard still permits nonzero winding around
  the pole and must not replace the filled-region guard for zero contour.

This checkpoint verifies actual one-face and one-split integer identities.
The arbitrary-depth summation and Cauchy-name contour transport remain hand
results, supported by the earlier checked abstract boundary file; they are
not claimed as a composed Lean integral theorem. No induction is used in
this local file. An arbitrary finite mesh still needs a general
composition proof, unless its oriented incidence balance is supplied and
checked directly. No claim of primitive-free arithmetic is made.
-/
