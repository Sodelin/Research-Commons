import RationalMesh
set_option autoImplicit false
namespace RealNames
open MeshNames
def cross (a b : Fraction) : Int := a.num*Int.ofNat b.den-b.num*Int.ofNat a.den
def denom (a b : Fraction) : Int := Int.ofNat a.den*Int.ofNat b.den

theorem close_view (k : Nat) (a b : Fraction) :
    close k a b ↔ -denom a b≤Int.ofNat k*cross a b ∧ Int.ofNat k*cross a b≤denom a b := Iff.rfl

theorem denom_nonneg (a b : Fraction) : 0≤denom a b :=
  Int.mul_nonneg (Int.ofNat_zero_le a.den) (Int.ofNat_zero_le b.den)

theorem close_refl (k : Nat) (a : Fraction) : close k a a := by
  rw [close_view]
  have h := denom_nonneg a a
  simp only [cross,Int.sub_self,Int.mul_zero]
  exact ⟨(Int.neg_nonpos_of_nonneg h),h⟩

theorem close_symm (k : Nat) (a b : Fraction) (h : close k a b) : close k b a := by
  rw [close_view] at h ⊢
  have d : denom b a=denom a b := Int.mul_comm _ _
  have c : cross b a= -cross a b := by
    unfold cross
    omega
  rw [d,c,Int.mul_neg]
  exact ⟨Int.neg_le_neg h.2,by simpa only [Int.neg_neg] using Int.neg_le_neg h.1⟩

theorem half_close_triangle (k : Nat) (a b c : Fraction)
    (h₁ : close (2*k) a b) (h₂ : close (2*k) b c) : close k a c := by
  let A : Int := Int.ofNat a.den
  let B : Int := Int.ofNat b.den
  let C : Int := Int.ofNat c.den
  let K : Int := Int.ofNat k
  rw [close_view] at h₁ h₂ ⊢
  change -(A*C)≤K*cross a c ∧ K*cross a c≤A*C
  have d : Int.ofNat (2*k)=2*K := Int.natCast_mul _ _
  rw [d] at h₁ h₂
  have a0 : 0≤A := Int.ofNat_zero_le _
  have c0 : 0≤C := Int.ofNat_zero_le _
  have pos : 0<2*B := Int.mul_pos (by decide) (Int.ofNat_pos.mpr b.positive)
  have s₁ := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h₁.1 c0)
    (Int.mul_le_mul_of_nonneg_left h₂.1 a0)
  have s₂ := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h₁.2 c0)
    (Int.mul_le_mul_of_nonneg_left h₂.2 a0)
  have den1 : C*denom a b=(B*(A*C)) := by unfold denom A B C; ac_rfl
  have den2 : A*denom b c=(B*(A*C)) := by unfold denom A B C; ac_rfl
  have csum : C*cross a b+A*cross b c=B*cross a c := by
    unfold cross
    change C*(a.num*B-b.num*A)+A*(b.num*C-c.num*B)=B*(a.num*C-c.num*A)
    simp only [Int.mul_sub]
    have e₁ : C*(a.num*B)=B*(a.num*C) := by ac_rfl
    have e₂ : C*(b.num*A)=A*(b.num*C) := by ac_rfl
    have e₃ : A*(c.num*B)=B*(c.num*A) := by ac_rfl
    rw [e₁,e₂,e₃]
    omega
  have mulsum : C*((2*K)*cross a b)+A*((2*K)*cross b c)=(2*B)*(K*cross a c) := by
    calc
      _ = (2*K)*(C*cross a b+A*cross b c) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
      _ = _ := by rw [csum]; ac_rfl
  rw [Int.mul_neg,Int.mul_neg,den1,den2,mulsum] at s₁
  rw [den1,den2,mulsum] at s₂
  have s₃ : (2*B)*(-(A*C))= -(B*(A*C)) + -(B*(A*C)) := by
    rw [Int.mul_neg,Int.mul_assoc]
    omega
  have s₄ : (2*B)*(A*C)=B*(A*C)+B*(A*C) := by rw [Int.mul_assoc]; omega
  rw [←s₃] at s₁
  rw [←s₄] at s₂
  exact ⟨Int.le_of_mul_le_mul_left s₁ pos,Int.le_of_mul_le_mul_left s₂ pos⟩

structure Name where
  value : Nat → Fraction
  cauchy : ∀ k, ∃ n, ∀ i j, n≤i → n≤j → close k (value i) (value j)

def EqName (a b : Name) : Prop :=
  ∀ k, ∃ n, ∀ i, n≤i → close k (a.value i) (b.value i)

theorem eq_refl (a : Name) : EqName a a := fun k => ⟨0,fun i _ => close_refl k (a.value i)⟩
theorem eq_symm {a b : Name} (h : EqName a b) : EqName b a := by
  intro k
  obtain ⟨n,e⟩ := h k
  exact ⟨n,fun i hi => close_symm _ _ _ (e i hi)⟩
theorem eq_trans {a b c : Name} (h : EqName a b) (j : EqName b c) : EqName a c := by
  intro k
  obtain ⟨n,hn⟩ := h (2*k)
  obtain ⟨m,hm⟩ := j (2*k)
  exact ⟨max n m,fun i hi => half_close_triangle k _ _ _
    (hn i (Nat.le_trans (Nat.le_max_left _ _) hi))
    (hm i (Nat.le_trans (Nat.le_max_right _ _) hi))⟩

instance nameSetoid : Setoid Name := ⟨EqName,eq_refl,eq_symm,eq_trans⟩
def CompletedCarrier := Quotient nameSetoid
def integralName (I : RationalMesh.Input) : Name where
  value := RationalMesh.name I
  cauchy := fun k => ⟨k, fun i j hi hj => RationalMesh.input_name I k i j hi hj⟩
def integralClass (I : RationalMesh.Input) : CompletedCarrier :=
  Quotient.mk nameSetoid (integralName I)
theorem integral_respects {I J : RationalMesh.Input} (h : EqName (integralName I) (integralName J)) :
    integralClass I=integralClass J := Quotient.sound h

#print axioms half_close_triangle
#print axioms eq_trans
#print axioms integralClass
#print axioms integral_respects
end RealNames
