import RealAdd
set_option autoImplicit false
namespace RealNames
open MeshNames

def fractionNeg (a : Fraction) : Fraction := ⟨-a.num,a.den,a.positive⟩

theorem neg_preserves_close (k : Nat) (a b : Fraction) (h : close k a b) :
    close k (fractionNeg a) (fractionNeg b) := by
  rw [close_view] at h ⊢
  have same : denom (fractionNeg a) (fractionNeg b) = denom a b := rfl
  have opposite : cross (fractionNeg a) (fractionNeg b) = -cross a b := by
    simp only [fractionNeg,cross,Int.neg_mul]
    omega
  rw [same, opposite, Int.mul_neg]
  exact ⟨Int.neg_le_neg h.2, by simpa only [Int.neg_neg] using Int.neg_le_neg h.1⟩

def negName (a : Name) : Name where
  value n := fractionNeg (a.value n)
  cauchy k := by
    obtain ⟨n,h⟩ := a.cauchy k
    exact ⟨n,fun i j hi hj => neg_preserves_close k _ _ (h i j hi hj)⟩

theorem neg_respects {a b : Name} (h : EqName a b) : EqName (negName a) (negName b) := by
  intro k
  obtain ⟨n,s⟩ := h k
  exact ⟨n,fun i hi => neg_preserves_close k _ _ (s i hi)⟩

def negClass (a : CompletedCarrier) : CompletedCarrier :=
  Quotient.liftOn a (fun x => Quotient.mk nameSetoid (negName x))
    (fun _ _ h => Quotient.sound (neg_respects h))

def zeroFraction : Fraction := ⟨0,1,by decide⟩
def zeroName : Name where
  value _ := zeroFraction
  cauchy k := ⟨0,fun _ _ _ _ => close_refl k zeroFraction⟩
def zeroClass : CompletedCarrier := Quotient.mk nameSetoid zeroName

theorem add_neg_name (a : Name) : EqName (addName a (negName a)) zeroName := by
  intro k
  refine ⟨0,fun i _ => ?_⟩
  rw [close_view]
  have z : cross ((addName a (negName a)).value i) (zeroName.value i) = 0 := by
    simp [addName, negName, zeroName, cross, fractionAdd, fractionNeg, zeroFraction, Int.neg_mul, Int.add_right_neg]
  rw [z,Int.mul_zero]
  exact ⟨Int.neg_nonpos_of_nonneg (denom_nonneg _ _),denom_nonneg _ _⟩

theorem add_neg_class (a : CompletedCarrier) : addClass a (negClass a) = zeroClass := by
  refine Quotient.inductionOn a (fun x => ?_)
  exact Quotient.sound (add_neg_name x)

#print axioms neg_respects
#print axioms add_neg_class
end RealNames
