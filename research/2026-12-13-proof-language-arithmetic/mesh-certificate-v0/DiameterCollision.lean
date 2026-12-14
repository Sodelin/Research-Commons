import Init
import Init.Omega
set_option autoImplicit false
namespace DiameterCollision

abbrev Pt := Int × Int
def d2 (p q : Pt) := (p.1-q.1)*(p.1-q.1)+(p.2-q.2)*(p.2-q.2)
def det (p q : Pt) := p.1*q.2-p.2*q.1
def turn (p q r : Pt) := det p q + det q r + det r p
def A : Pt := (0,0)
def B : Pt := (48,-14)
def C : Pt := (96,0)
def T : Pt := (40,42)
def U : Pt := (12,35)

-- Every nonincident vertex is strictly left of each directed side.
-- AC is the unique longest vertex pair. The Pitot equality fails.
def cert (p : Pt) (a b c d D P S : Int) : Prop :=
  0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<D ∧
  0<turn A B C ∧ 0<turn B C p ∧ 0<turn C p A ∧ 0<turn p A B ∧
  d2 A B=a*a ∧ d2 B C=b*b ∧ d2 C p=c*c ∧ d2 p A=d*d ∧
  a<D ∧ b<D ∧ c<D ∧ d<D ∧ d2 B p<D*D ∧ d2 A C=D*D ∧
  a+b+c+d=P ∧ a+c≠b+d ∧
  det A B + det B C + det C p + det p A = 2*S

theorem collision :
    cert T 50 50 70 58 96 228 2688 ∧
    cert U 50 50 91 37 96 228 2352 ∧ (2688:Int) ≠ 2352 := by
  unfold cert
  decide

theorem no_recovery :
    ¬ ∃ f : Int → Int → Int, ∀ p a b c d D P S, cert p a b c d D P S → f D P = S := by
  rintro ⟨f,h⟩
  exact collision.2.2 ((h _ _ _ _ _ _ _ _ collision.1).symm.trans
    (h _ _ _ _ _ _ _ _ collision.2.1))

-- Diameter bound for ALL (including irrational) convex combinations
-- follows by convexity of a closed ball, applied once to each argument.
-- Here is the elementary cleared single-segment algebra for that step.
def sq (x : Int) := x*x

theorem ball {x y u v r a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : sq x + sq y ≤ sq r) (hu : sq u + sq v ≤ sq r) :
    sq (a*x + b*u) + sq (a*y + b*v) ≤ sq (a+b)*sq r := by
  have nn (t : Int) : 0 ≤ sq t := by
    by_cases p : 0≤t
    · exact Int.mul_nonneg p p
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega : t≤0) (by omega)
  have e := Int.mul_nonneg (Int.mul_nonneg ha hb) (Int.add_nonneg (nn (x-u)) (nn (y-v)))
  have w := Int.mul_le_mul_of_nonneg_left (Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left hx ha) (Int.mul_le_mul_of_nonneg_left hu hb)) (Int.add_nonneg ha hb)
  simp only [sq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at e w ⊢
  omega

#print axioms collision
#print axioms no_recovery
#print axioms ball
end DiameterCollision
