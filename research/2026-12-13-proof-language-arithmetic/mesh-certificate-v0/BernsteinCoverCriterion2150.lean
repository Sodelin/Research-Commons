import BernsteinNamedPruned2145
import BernsteinCoverDirect2145
set_option autoImplicit false
namespace CoefficientPole.BernsteinCoverCriterion2150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open FiniteMarginCover (Cell Covers Local)
open BernsteinLocalMargin2140 (NamedAway named_away_iff signedOfAway)

def HasCover (p : Row) (a b : Value) : Prop :=
  ∃ cells : List Cell, Covers cells a b ∧ ∀ c ∈ cells, Local (read p) c

theorem singleton (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (k : Int) (K : 0<k) (H : NamedAway p a b k) :
    Covers [(a,b)] a b ∧ Local (read p) (a,b) := by
  refine ⟨fun t I => ⟨(a,b),List.mem_cons_self,I⟩,?_⟩
  obtain ⟨sign,S⟩ := signedOfAway p a b O k K ((named_away_iff p a b k).mp H)
  cases sign
  · left
    refine ⟨⟨1,k,K⟩,by change (0:Int)<1; decide,?_⟩
    intro t I
    have T := S t I
    change 1*(read p t).d ≤ (read p t).v*k
    simpa only [Int.mul_comm k] using T
  · right
    refine ⟨⟨-1,k,K⟩,by change (0:Int)< -(-1); decide,?_⟩
    intro t I
    have T := S t I
    change 1*(read (RowSignReflection.reflected p) t).d ≤
      k*(read (RowSignReflection.reflected p) t).v at T
    rw [RowSignReflection.read_eq] at T
    change 1*(read p t).d ≤ k*(-(read p t).v) at T
    change (read p t).v*k ≤ -(1:Int)*(read p t).d
    rw [Int.mul_neg,Int.one_mul] at T
    rw [Int.neg_mul,Int.one_mul,Int.mul_comm _ k]
    exact Int.le_neg_of_le_neg T

theorem exact (p : Row) (a b : Value) (O : WindowSlope.le a b) :
    HasCover p a b ↔ ∃ k, 0<k ∧ NamedAway p a b k := by
  constructor
  · rintro ⟨cells,C,H⟩
    obtain ⟨k,K,A⟩ := BernsteinLocalMargin2140.coverAway (read p) a b cells C H
    exact ⟨k,K,(named_away_iff p a b k).mpr A⟩
  · rintro ⟨k,K,H⟩
    obtain ⟨C,L⟩ := singleton p a b O k K H
    refine ⟨[(a,b)],C,?_⟩
    intro c M
    have E : c=(a,b) := List.mem_singleton.mp M
    rwa [E]

theorem pruned (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    HasCover p a b ↔ ∃ n, (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true :=
  (exact p a b O).trans (BernsteinNamedPruned2145.exact p a b O W cs).symm

#print axioms exact
#print axioms pruned
end CoefficientPole.BernsteinCoverCriterion2150
