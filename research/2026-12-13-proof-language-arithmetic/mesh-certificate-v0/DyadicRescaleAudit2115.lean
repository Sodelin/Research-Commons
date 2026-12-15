import AutomaticCapAudit2110
import AutoCompactFTC2110
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096
namespace CoefficientPole.DyadicRescaleAudit
open MasonGeneralRationalABC (Row)
open AutomaticCapAudit (a b miss miss2 budget)
open CompactEagerFTC (check compact)
def scaled (s : Int) (h : 0<s) : Row := ⟨[s,-5*s,7*s],s,Int.ne_of_gt h⟩
def four := scaled 4 (by decide)
def eight := scaled 8 (by decide)
def sixteen := scaled 16 (by decide)
def trial (p : Row) (m : Int) (n : Nat) := check p a b m (AutoCompactFTC.upper p a b) n
#eval (budget miss2 1,budget four 2,budget eight 5,budget sixteen 10)
#eval ((List.range 8).map (trial eight 5),(List.range 8).map (trial eight 6),
  (List.range 8).map (trial sixteen 10))
theorem sameEight (x : ModulusZone.Value) :
    AdjacentSplice.Same (MasonGuardRational.read miss x) (MasonGuardRational.read eight x) := by
  have P : AffineQuarticRegression.paired (MasonGuardPacket.coefficients miss)
      (MasonGuardPacket.coefficients eight) := by
    refine ⟨?_,?_,?_,True.intro⟩ <;> (unfold AdjacentSplice.Same; decide)
  exact AdjacentSplice.same_trans (MasonGuardPacket.readPacket miss x).symm
    (AdjacentSplice.same_trans (AffineQuarticRegression.carry P x) (MasonGuardPacket.readPacket eight x))
theorem budgetGain : budget miss2 1=12 ∧ budget four 2=12 ∧ budget eight 5=10 ∧
    trial eight 5 3=false ∧ trial eight 5 4=true := by decide
theorem impossibleSix (m : Int) (h : 6≤m) (n : Nat) : trial eight m n=false := by
  cases C : trial eight m n
  · rfl
  · change EagerBernsteinFTC.check (compact eight) a b m (AutoCompactFTC.upper eight a b) n=true at C
    rw [EagerBernsteinFTC.exact] at C
    have v := (BernsteinRecursiveGeneric2040.sound _ _ C 9 5 (by decide) (by decide)).1
    change m*2744≤14112 at v
    omega
theorem bestBudget (m k : Int) (n : Nat) (K : 0<k)
    (B : WindowBernsteinAlias.widthStock (compact eight) a b≤k*m) (T : trial eight m n=true) :
    10≤k := by
  have M : m≤5 := by
    by_cases H : 6≤m
    · exact False.elim (Bool.noConfusion ((impossibleSix m H n).symm.trans T))
    · omega
  have U := Int.mul_le_mul_of_nonneg_left M (Int.le_of_lt K)
  have V := Int.le_trans B U
  change 48≤k*5 at V
  omega
#print axioms sameEight
#print axioms budgetGain
#print axioms impossibleSix
#print axioms bestBudget
end CoefficientPole.DyadicRescaleAudit
