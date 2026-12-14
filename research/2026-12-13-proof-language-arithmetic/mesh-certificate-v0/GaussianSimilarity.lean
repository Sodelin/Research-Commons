import GaussianReciprocal
import SquarePeriod
set_option autoImplicit false
namespace GaussianSimilarity
open GaussianCleared

-- Tag z and an arbitrary oriented displacement e. The coefficient
-- pair is the cleared real/imaginary reading of displacement over tag.
def receipt (z e : G) : G × Int := ((dot e z,det z e),normSq z)

def same (a b : G × Int) : Prop :=
  a.2*b.1.1=b.2*a.1.1 ∧ a.2*b.1.2=b.2*a.1.2

theorem dot_mul (w e z : G) :
    dot (mul w e) (mul w z)=normSq w*dot e z := by
  rcases w with ⟨x,y⟩
  rcases e with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  simp only [dot,mul,normSq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem det_mul (w z e : G) :
    det (mul w z) (mul w e)=normSq w*det z e := by
  rcases w with ⟨x,y⟩
  rcases e with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  simp only [det,mul,normSq,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

-- Actual finite complex receipts are preserved under every common
-- nonzero Gaussian similarity, not just a quarter turn or real scale.
-- The nonzero guard is needed for physically valid denominators.
theorem similarity (w z e : G) (hw : 0<normSq w) (hz : 0<normSq z) :
    0<(receipt z e).2 ∧ 0<(receipt (mul w z) (mul w e)).2 ∧
    same (receipt z e) (receipt (mul w z) (mul w e)) := by
  unfold receipt same
  simp only [Prod.fst,Prod.snd,dot_mul,det_mul,norm_mul]
  exact ⟨hz,Int.mul_pos hw hz,by ac_rfl,by ac_rfl⟩

-- Orientation reversal negates both components. Reflection conjugates
-- them instead; in particular it need not negate the real component.
theorem reverse (z e : G) :
   receipt z (neg e)= (neg (receipt z e).1,(receipt z e).2) := by
  rcases e with ⟨a,b⟩
  rcases z with ⟨x,y⟩
  simp only [receipt,neg,dot,det,Int.neg_mul,Int.mul_neg,Int.neg_add,Int.neg_sub]
  congr 2 <;> omega

theorem reflection (z e : G) :
   receipt (conj z) (conj e)=(conj (receipt z e).1,(receipt z e).2) := by
  rcases e with ⟨a,b⟩
  rcases z with ⟨x,y⟩
  simp only [receipt,conj,normSq,dot,det,Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.neg_sub]
  congr 2 <;> omega

def affine (w c z : G) : G := add c (mul w z)

theorem affine_difference (w c a b : G) :
    sub (affine w c a) (affine w c b)=mul w (sub a b) := by
  rcases w with ⟨x,y⟩
  rcases c with ⟨u,v⟩
  rcases a with ⟨a₀,a₁⟩
  rcases b with ⟨b₀,b₁⟩
  simp only [affine,sub,add,mul,Int.mul_sub]
  congr 1 <;> omega

def tagged (pole a tag b : G) : G × Int := receipt (sub tag pole) (sub b a)

-- Covariance moves the pole with the contour. A fixed pole would not
-- generally give the same result under translation of the contour.
theorem affine_tagged (w c pole a tag b : G) (hw : 0<normSq w)
    (hz : 0<normSq (sub tag pole)) :
    0<(tagged pole a tag b).2 ∧
    0<(tagged (affine w c pole) (affine w c a) (affine w c tag) (affine w c b)).2 ∧
    same (tagged pole a tag b)
      (tagged (affine w c pole) (affine w c a) (affine w c tag) (affine w c b)) := by
  unfold tagged
  rw [affine_difference,affine_difference]
  exact similarity w (sub tag pole) (sub b a) hw hz

-- The midpoint square reader is an explicit instance. The doubling
-- avoids assuming division by two in the Gaussian integer substrate.
theorem midpoint_recovers (a b : G) :
    SquarePeriod.atEdge a b = receipt (add a b) (scale 2 (sub b a)) := by
  rcases a with ⟨a₀,a₁⟩
  rcases b with ⟨b₀,b₁⟩
  simp only [SquarePeriod.atEdge,receipt,add,sub,scale,dot,det,normSq,
    Int.mul_sub,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms affine_tagged
#print axioms midpoint_recovers
#print axioms similarity
#print axioms reverse
#print axioms reflection
end GaussianSimilarity
