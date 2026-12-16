import FiniteBufferedCover0240
set_option autoImplicit false
namespace CoefficientPole.TouchingCoverObstruction0240
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Sep)
open WindowSlope (le)
open CutAudit (lt)
open WindowOscillation (InWindow)

/-- The two closed unit intervals really do cover the ambient interval. -/
theorem cover :
    ∀ t, InWindow t (atom (-1)) (atom 1) →
      InWindow t (atom (-1)) (atom 0) ∨ InWindow t (atom 0) (atom 1) := by
  intro t H
  rcases Int.le_total t.v 0 with L|R
  · exact .inl ⟨H.1,by change t.v*1≤0*t.d; rw [Int.mul_one,Int.zero_mul]; exact L⟩
  · exact .inr ⟨by change 0*t.d≤t.v*1; rw [Int.mul_one,Int.zero_mul]; exact R,H.2⟩

/-- But no positive common mesh precision forces every whole cell into
    one member. The example crosses the touching seam at zero. -/
theorem arbitrarilySmallCrossing (m : Int) (M : 0<m) :
    ∃ u v, InWindow u (atom (-1)) (atom 1) ∧ InWindow v (atom (-1)) (atom 1) ∧
      lt u v ∧ ¬Sep m u v ∧
      ¬(InWindow u (atom (-1)) (atom 0) ∧ InWindow v (atom (-1)) (atom 0)) ∧
      ¬(InWindow u (atom 0) (atom 1) ∧ InWindow v (atom 0) (atom 1)) := by
  let d := 2*m+1
  have D0 : 0≤2*m := Int.mul_nonneg (by decide) (Int.le_of_lt M)
  have D1 : 1≤d := Int.le_add_of_nonneg_left D0
  have P : 0<d := Int.lt_of_lt_of_le (by decide) D1
  let u : Value := ⟨-1,d,P⟩
  let v : Value := ⟨1,d,P⟩
  refine ⟨u,v,?_,?_,?_,?_,?_,?_⟩
  · change (-1)*d≤(-1)*1 ∧ (-1)*1≤1*d
    simp only [Int.neg_mul,Int.one_mul,Int.mul_one]
    exact ⟨Int.neg_le_neg D1,Int.le_trans (by decide) (Int.le_of_lt P)⟩
  · change (-1)*d≤1*1 ∧ 1*1≤1*d
    simp only [Int.neg_mul,Int.one_mul,Int.mul_one]
    exact ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.le_of_lt P)) (by decide),D1⟩
  · change (-1)*d<1*d
    simp only [Int.neg_mul,Int.one_mul]
    exact Int.lt_of_le_of_lt (Int.neg_nonpos_of_nonneg (Int.le_of_lt P)) P
  · intro B
    change d*d ≤ m*(1*d-(-1)*d) at B
    have E : m*(1*d-(-1)*d)=(2*m)*d := by
      simp only [Int.one_mul,Int.neg_mul,Int.sub_neg]
      rw [show d+d=(2:Int)*d by rw [show (2:Int)=1+1 from rfl,Int.add_mul,Int.one_mul]]
      ac_rfl
    rw [E] at B
    have K := Int.le_of_mul_le_mul_right B P
    exact Int.not_le_of_gt (Int.lt_add_of_pos_right (2*m) (by decide : (0:Int)<1)) K
  · rintro ⟨_,_,B⟩
    change 1*1≤0*d at B
    rw [Int.mul_one,Int.zero_mul] at B
    exact (show ¬(1:Int)≤0 by decide) B
  · rintro ⟨⟨B,_⟩,_⟩
    change 0*d≤(-1)*1 at B
    rw [Int.mul_one,Int.zero_mul] at B
    exact (show ¬(0:Int)≤-1 by decide) B

#print axioms cover
#print axioms arbitrarilySmallCrossing
end CoefficientPole.TouchingCoverObstruction0240
