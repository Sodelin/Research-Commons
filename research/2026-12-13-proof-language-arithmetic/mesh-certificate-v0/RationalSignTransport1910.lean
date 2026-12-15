import BezoutTaylorReserve1905
set_option autoImplicit false
namespace RationalSignTransport
open ModulusZone (Value)
open MovingWindow (Near)
open OrientedCut (neg)
open RelationalTail (Sep)

theorem positive {x y : Value} {k : Int} (p : 0<k)
    (g : x.d≤k*x.v) (h : ¬Sep k y x) : 0<y.v := by
  by_cases H : 0<y.v
  · exact H
  · have N := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt H) (Int.le_of_lt x.pos)
    have G := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt y.pos)
    have X := Int.add_le_add_left (Int.neg_le_neg N) (x.v*y.d)
    simp only [Int.neg_zero,Int.add_zero,←Int.sub_eq_add_neg] at X
    have K := Int.mul_le_mul_of_nonneg_left X (Int.le_of_lt p)
    rw [Int.mul_assoc,Int.mul_comm x.d y.d] at G
    exact False.elim (h (Int.le_trans G K))

theorem negative {x y : Value} {k : Int} (p : 0<k)
    (g : x.d≤k*(-x.v)) (h : ¬Sep k x y) : y.v<0 := by
  have F : ¬Sep k (neg y) (neg x) := fun Q=>h (OrientedCut.reflected.mp Q)
  have L := positive (x:=neg x) (y:=neg y) p g F
  change 0 < -y.v at L
  by_cases Y : y.v<0
  · exact Y
  · have N := Int.neg_le_neg (Int.le_of_not_gt Y)
    rw [Int.neg_zero] at N
    exact False.elim ((Int.not_lt.mpr N) L)

/-- Off-grid opposite signs survive two independent recodings within the
    certified error tolerance. There is no common denominator premise. -/
theorem opposed {x y u v : Value} {k : Int} (p : 0<k)
    (xn : x.d≤k*(-x.v)) (yp : y.d≤k*y.v)
    (U : Near k x u) (V : Near k y v) : u.v<0 ∧ 0<v.v :=
  ⟨negative p xn U.1,positive p yp V.2⟩

#print axioms positive
#print axioms negative
#print axioms opposed
end RationalSignTransport
