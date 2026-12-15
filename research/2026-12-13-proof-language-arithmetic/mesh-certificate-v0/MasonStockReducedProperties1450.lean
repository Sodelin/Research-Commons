import MasonNormalizedBasis1445
import Init.Data.Int.DivMod.Lemmas
set_option autoImplicit false
namespace CoefficientPole.MasonStockReducedProperties
open MasonRawMultiplicityBasis (Basis)
open MasonStockRatioReduce (reduce content)
open MasonNormalizedBasis (positiveStocks)

theorem reduced_coprime {p : List Int} (B : Basis p) :
    Nat.gcd (reduce B).l.natAbs (reduce B).r.natAbs = 1 := by
  let g := content B.l B.r
  have pos := Int.natAbs_pos.mpr B.liveL
  have g0 : g≠0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ pos)
  have ig0 : (g:Int)≠0 := Int.ofNat_ne_zero.mpr g0
  have bl : (g:Int) ∣ B.l := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have br : (g:Int) ∣ B.r := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  change Nat.gcd (B.l/(g:Int)).natAbs (B.r/(g:Int)).natAbs=1
  have abs_eq (z : Int) (d : (g:Int)∣z) :
      (z/(g:Int)).natAbs=z.natAbs/g := by
    have h := congrArg Int.natAbs (Int.mul_ediv_cancel' d)
    rw [Int.natAbs_mul] at h
    change g*(z/(g:Int)).natAbs=z.natAbs at h
    have e := congrArg (·/g) h
    change (g*(z/(g:Int)).natAbs)/g = z.natAbs/g at e
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero g0)] at e
    exact e
  rw [abs_eq B.l bl,abs_eq B.r br]
  exact Nat.gcd_div_gcd_div_gcd_of_pos_left pos

theorem positiveStock {p : List Int} (B : Basis p) : 0<(positiveStocks B).l := by
  unfold positiveStocks
  split
  · rename_i neg
    change 0 < -B.l
    have z := Int.neg_lt_neg neg
    rw [Int.neg_zero] at z
    exact z
  · rename_i h
    apply Int.lt_of_not_ge
    intro le
    exact B.liveL (Int.le_antisymm le (Int.le_of_not_gt h))

theorem positive_keeps_gcd {p : List Int} (B : Basis p) :
    Nat.gcd (positiveStocks B).l.natAbs (positiveStocks B).r.natAbs =
      Nat.gcd B.l.natAbs B.r.natAbs := by
  unfold positiveStocks
  split
  · change Nat.gcd (-B.l).natAbs (-B.r).natAbs=_
    rw [Int.natAbs_neg,Int.natAbs_neg]
  · rfl

theorem rawStocks {p : List Int} {B : Basis p} (H : MasonNormalizedBasis.compute p=some B) :
    (0<B.l) ∧ Nat.gcd B.l.natAbs B.r.natAbs=1 := by
  unfold MasonNormalizedBasis.compute at H
  cases e : MasonRawMultiplicityBasis.compute p with
  | none =>
    rw [e] at H
    cases H
  | some original =>
    rw [e] at H
    rw [←Option.some.inj H]
    exact ⟨positiveStock _,(positive_keeps_gcd _).trans (reduced_coprime _)⟩

#print axioms reduced_coprime
#print axioms positiveStock
#print axioms rawStocks
end CoefficientPole.MasonStockReducedProperties
