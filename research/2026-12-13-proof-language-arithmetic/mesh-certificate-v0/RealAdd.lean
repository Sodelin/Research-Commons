import RealNames
set_option autoImplicit false
namespace RealNames
open MeshNames

def fractionAdd (a b : Fraction) : Fraction :=
  ⟨a.num*Int.ofNat b.den+b.num*Int.ofNat a.den,a.den*b.den,Nat.mul_pos a.positive b.positive⟩

theorem add_cross (a b c d : Fraction) :
    cross (fractionAdd a c) (fractionAdd b d) =
      denom c d*cross a b+denom a b*cross c d := by
  let A := Int.ofNat a.den
  let B := Int.ofNat b.den
  let C := Int.ofNat c.den
  let D := Int.ofNat d.den
  unfold cross
  simp only [fractionAdd,show Int.ofNat (b.den*d.den)=B*D from Int.natCast_mul _ _,
    show Int.ofNat (a.den*c.den)=A*C from Int.natCast_mul _ _]
  change (a.num*C+c.num*A)*(B*D)-(b.num*D+d.num*B)*(A*C) =
    (C*D)*(a.num*B-b.num*A)+(A*B)*(c.num*D-d.num*C)
  simp only [Int.add_mul,Int.mul_sub]
  have e₁ : (a.num*C)*(B*D)=(C*D)*(a.num*B) := by ac_rfl
  have e₂ : (c.num*A)*(B*D)=(A*B)*(c.num*D) := by ac_rfl
  have e₃ : (b.num*D)*(A*C)=(C*D)*(b.num*A) := by ac_rfl
  have e₄ : (d.num*B)*(A*C)=(A*B)*(d.num*C) := by ac_rfl
  rw [e₁,e₂,e₃,e₄]
  omega

theorem add_denom (a b c d : Fraction) :
    denom (fractionAdd a c) (fractionAdd b d)=denom a b*denom c d := by
  unfold denom
  simp only [fractionAdd,show Int.ofNat (a.den*c.den)=Int.ofNat a.den*Int.ofNat c.den from Int.natCast_mul _ _,
    show Int.ofNat (b.den*d.den)=Int.ofNat b.den*Int.ofNat d.den from Int.natCast_mul _ _]
  ac_rfl

theorem close_add (k : Nat) (a b c d : Fraction)
    (h₁ : close (2*k) a b) (h₂ : close (2*k) c d) :
    close k (fractionAdd a c) (fractionAdd b d) := by
  rw [close_view] at h₁ h₂ ⊢
  rw [add_cross,add_denom,Int.mul_add]
  let A := denom a b
  let B := denom c d
  let K := Int.ofNat k
  have ek : Int.ofNat (2*k)=2*K := Int.natCast_mul _ _
  rw [ek] at h₁ h₂
  have lo := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h₁.1 (denom_nonneg c d))
    (Int.mul_le_mul_of_nonneg_left h₂.1 (denom_nonneg a b))
  have hi := Int.add_le_add (Int.mul_le_mul_of_nonneg_left h₁.2 (denom_nonneg c d))
    (Int.mul_le_mul_of_nonneg_left h₂.2 (denom_nonneg a b))
  have e₁ : B*((2*K)*cross a b)=2*(K*(B*cross a b)) := by ac_rfl
  have e₂ : A*((2*K)*cross c d)=2*(K*(A*cross c d)) := by ac_rfl
  change B*(-A)+A*(-B)≤B*((2*K)*cross a b)+A*((2*K)*cross c d) at lo
  change B*((2*K)*cross a b)+A*((2*K)*cross c d)≤B*A+A*B at hi
  rw [Int.mul_neg,Int.mul_neg,Int.mul_comm B A,e₁,e₂] at lo
  rw [Int.mul_comm B A,e₁,e₂] at hi
  change -(A*B)≤K*(B*cross a b)+K*(A*cross c d) ∧
    K*(B*cross a b)+K*(A*cross c d)≤A*B
  constructor <;> omega

def addName (a b : Name) : Name where
  value n := fractionAdd (a.value n) (b.value n)
  cauchy := by
    intro k
    obtain ⟨n,hn⟩ := a.cauchy (2*k)
    obtain ⟨m,hm⟩ := b.cauchy (2*k)
    refine ⟨max n m,?_⟩
    intro i j hi hj
    exact close_add _ _ _ _ _
      (hn i j (Nat.le_trans (Nat.le_max_left _ _) hi) (Nat.le_trans (Nat.le_max_left _ _) hj))
      (hm i j (Nat.le_trans (Nat.le_max_right _ _) hi) (Nat.le_trans (Nat.le_max_right _ _) hj))

theorem add_respects {a b c d : Name} (h : EqName a b) (j : EqName c d) :
    EqName (addName a c) (addName b d) := by
  intro k
  obtain ⟨n,hn⟩ := h (2*k)
  obtain ⟨m,hm⟩ := j (2*k)
  exact ⟨max n m,fun i hi => close_add _ _ _ _ _
    (hn i (Nat.le_trans (Nat.le_max_left _ _) hi))
    (hm i (Nat.le_trans (Nat.le_max_right _ _) hi))⟩

def addClass (a b : CompletedCarrier) : CompletedCarrier :=
  Quotient.liftOn₂ a b (fun x y => Quotient.mk nameSetoid (addName x y))
    (fun _ _ _ _ h j => Quotient.sound (add_respects h j))

#print axioms close_add
#print axioms add_respects
#print axioms addClass
end RealNames
