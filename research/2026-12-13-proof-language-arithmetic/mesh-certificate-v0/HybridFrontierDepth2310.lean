import PairedBernsteinSearch2305
import BernsteinDepthBudget2130
set_option autoImplicit false
namespace CoefficientPole.HybridFrontierDepth2310
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (mid Sep)
open WindowSlope (le)
open CutAudit (lt)
open HybridRootChain2305 (CellCheck fixedFrontier search)

def gap (a b : Value) := b.v*a.d-a.v*b.d
def stock (a b : Value) := a.d*b.d

/-- A rational width bound using original stocks, not normalized recoding. -/
def Within (a b x y : Value) (d : Nat) : Prop :=
    gap x y * stock a b * (2:Int)^d ≤ gap a b * stock x y

private theorem leStrict {a b c : Value} (L : le a b) (R : lt b c) : lt a c := by
  have X := Int.mul_le_mul_of_nonneg_right L (Int.le_of_lt c.pos)
  have Y := Int.mul_lt_mul_of_pos_right R a.pos
  unfold lt le at *
  apply Int.lt_of_mul_lt_mul_right (a:=b.d) _ (Int.le_of_lt b.pos)
  exact Int.lt_of_le_of_lt (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using X)
    (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using Y)

private theorem strictLe {a b c : Value} (L : lt a b) (R : le b c) : lt a c := by
  have X := Int.mul_lt_mul_of_pos_right L c.pos
  have Y := Int.mul_le_mul_of_nonneg_right R (Int.le_of_lt a.pos)
  unfold lt le at *
  apply Int.lt_of_mul_lt_mul_right (a:=b.d) _ (Int.le_of_lt b.pos)
  exact Int.lt_of_lt_of_le (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using X)
    (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using Y)

theorem midpointStrict {a b : Value} (H : lt a b) : lt a (mid a b) ∧ lt (mid a b) b := by
  let k := a.d*b.d
  have K : 0<k := Int.mul_pos a.pos b.pos
  have J : 1≤ b.v*a.d-a.v*b.d := (SignedOrderCore.gap _ _).mp H
  have S : RelationalTail.Sep k a b := by
    unfold RelationalTail.Sep
    simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left J (Int.le_of_lt K)
  obtain ⟨A,B⟩ := RelationalTail.halve S
  have P : 0<2*k := Int.mul_pos (by decide) K
  exact ⟨RelationalTail.pos P A,RelationalTail.pos P B⟩

def deepEnough (a b : Value) (K : Int) : Nat :=
  (gap a b*K).natAbs.log2+1

theorem depthBound (a b : Value) (K : Int) :
    gap a b*K < (2:Int)^(deepEnough a b K) := by
  let T := gap a b*K
  have P : T.natAbs < 2^(T.natAbs.log2+1) := by
    by_cases H : T.natAbs=0
    · rw [H]; exact Nat.two_pow_pos _
    · exact (Nat.log2_lt H).mp (Nat.lt_succ_self _)
  have Q := Int.ofNat_lt.mpr P
  rw [Int.natCast_pow] at Q
  exact Int.lt_of_le_of_lt Int.le_natAbs Q

theorem narrow {a b x y : Value} {K : Int} (Kp : 0<K)
    (W : Within a b x y (deepEnough a b K)) : ¬ RelationalTail.Sep K x y := by
  intro H
  have B := depthBound a b K
  let F := (2:Int)^(deepEnough a b K)
  have FP : 0<F := Int.pow_pos (by decide)
  have SP : 0<stock a b := Int.mul_pos a.pos b.pos
  have TP : 0<stock x y := Int.mul_pos x.pos y.pos
  have B' : gap a b*K < F := B
  have W' : gap x y * (stock a b*F) ≤ gap a b*stock x y := by
    simpa only [Within,Int.mul_assoc] using W
  have V := Int.mul_le_mul_of_nonneg_right W' (Int.le_of_lt Kp)
  have U := Int.mul_le_mul_of_nonneg_right H (Int.le_of_lt (Int.mul_pos SP FP))
  change stock x y * (stock a b*F) ≤ (K*gap x y)*(stock a b*F) at U
  have A : stock x y * (stock a b*F) ≤ (gap a b*K)*stock x y := Int.le_trans U
    (by simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using V)
  have P : stock x y*F ≤ stock x y*(stock a b*F) := by
    have C := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤stock a b from SP) (Int.le_of_lt FP)
    rw [Int.one_mul] at C
    exact Int.mul_le_mul_of_nonneg_left C (Int.le_of_lt TP)
  have N := Int.lt_of_le_of_lt (Int.le_trans P A) (Int.mul_lt_mul_of_pos_right B' TP)
  exact Int.lt_irrefl _ (by simpa only [Int.mul_comm] using N)

#print axioms midpointStrict
#print axioms depthBound
#print axioms narrow
end CoefficientPole.HybridFrontierDepth2310
