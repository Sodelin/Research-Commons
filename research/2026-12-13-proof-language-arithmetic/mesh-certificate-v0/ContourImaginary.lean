import QuarterArcBridge
import GaussianReciprocal
set_option autoImplicit false
namespace ContourImaginary
open GaussianCleared
open GeometricShares (circleNum circleDen)
open QuarterArcBridge (SpeedReceipt den)

def half (d a b : Int) : Int :=
  (mul (circleNum d b) (conj (circleNum d a))).2

theorem half_exact (d a b : Int) :
    half d a b = ((d+d)*(b-a))*(d*d+a*b) := by
  simp only [half,mul,conj,circleNum,Int.mul_add,Int.add_mul,Int.mul_neg,
    Int.neg_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem half_band (d Q a b va vb : Int) (hd : 0<d) (hq : 0≤Q)
    (ha : 0≤a) (hab : a≤b)
    (ra : SpeedReceipt d Q a va) (rb : SpeedReceipt d Q b vb) :
    let A := den d a; let B := den d b;
    (b-a)*vb*(A*B) ≤ half d a b*(d*Q) ∧
    half d a b*(d*Q) ≤ (b-a)*va*(A*B) := by
  dsimp only
  let K := (b-a)*(2*(d*d)*Q)
  have hK : 0≤K := Int.mul_nonneg (by omega)
    (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))) hq)
  have hb : 0≤b := by omega
  have lower : den d a≤d*d+a*b :=
    Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_left hab ha)
  have upper : d*d+a*b≤den d b :=
    Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_right hab hb)
  have el : (b-a)*vb*(den d a*den d b)=K*den d a := by
    calc
      _ = (b-a)*(den d b*vb)*den d a := by simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = _ := by rw [rb.2]
  have eu : (b-a)*va*(den d a*den d b)=K*den d b := by
    calc
      _ = (b-a)*(den d a*va)*den d b := by simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      _ = _ := by rw [ra.2]
  have em : half d a b*(d*Q)=K*(d*d+a*b) := by
    rw [half_exact]
    unfold K
    rw [show d+d=2*d by omega]
    simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  rw [el,eu,em]
  exact ⟨Int.mul_le_mul_of_nonneg_left lower hK,Int.mul_le_mul_of_nonneg_left upper hK⟩

def actual (d a c b : Int) : Int :=
  (mul (sub (scale (circleDen d a) (circleNum d b))
            (scale (circleDen d b) (circleNum d a)))
       (conj (circleNum d c))).2

theorem actual_split (d a c b : Int) :
    actual d a c b = half d a c * circleDen d b + half d c b * circleDen d a := by
  simp only [actual,half,mul,conj,sub,scale,Int.mul_add,Int.add_mul,Int.mul_neg,
    Int.neg_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

theorem actual_band (d Q a c b va vc vb : Int) (hd : 0<d) (hq : 0≤Q)
    (ha : 0≤a) (hac : a≤c) (hcb : c≤b)
    (ra : SpeedReceipt d Q a va) (rc : SpeedReceipt d Q c vc) (rb : SpeedReceipt d Q b vb) :
    let S := den d a*den d c*den d b;
    (((c-a)*vc+(b-c)*vb)*S≤actual d a c b*(d*Q)) ∧
    (actual d a c b*(d*Q)≤((c-a)*va+(b-c)*vc)*S) := by
  dsimp only
  have hc : 0≤c := by omega
  have hb : 0≤b := by omega
  have nb : 0≤den d b := Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg hb hb)
  have na : 0≤den d a := Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg ha ha)
  obtain ⟨l₁,u₁⟩ := half_band d Q a c va vc hd hq ha hac ra rc
  obtain ⟨l₂,u₂⟩ := half_band d Q c b vc vb hd hq hc hcb rc rb
  have l := Int.add_le_add (Int.mul_le_mul_of_nonneg_right l₁ nb)
    (Int.mul_le_mul_of_nonneg_right l₂ na)
  have u := Int.add_le_add (Int.mul_le_mul_of_nonneg_right u₁ nb)
    (Int.mul_le_mul_of_nonneg_right u₂ na)
  have eq : actual d a c b = half d a c*den d b+half d c b*den d a :=
    actual_split d a c b
  rw [eq]
  constructor
  · simpa only [Int.add_mul,Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using l
  · simpa only [Int.add_mul,Int.mul_add,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using u

#print axioms half_exact
#print axioms half_band
#print axioms actual_split
#print axioms actual_band
end ContourImaginary
