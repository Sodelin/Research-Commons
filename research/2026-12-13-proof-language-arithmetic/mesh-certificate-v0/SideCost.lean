import SeamSplit
import RateMarkov
set_option autoImplicit false
namespace SideCost
open ModulusZone (Value)
open RelationalTail (Family Late Supply Lower Upper Sep)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open WindowSlope (le)
open CutAudit (lt)
open RateMarkov (signal zero unit)
variable {P : Nat → Prop} {x y : Value}

theorem bounded {n : Nat} (h : Late (signal P) n x) : le zero x ∧ le x (atom 1) := by
  rcases h with ⟨_,_,⟨_,rfl⟩|⟨j,_,_,rfl⟩⟩
  · exact ⟨refl _,weak (positive 0)⟩
  change 0*(Int.ofNat (j+1))≤1*1 ∧ 1*1≤1*Int.ofNat (j+1)
  rw [zeroTimes,Int.one_mul,Int.one_mul]
  exact ⟨weak (positive 0),positive j⟩

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

def LPO := ∀ P : Nat → Prop, (∀ n, P n ∨ ¬P n) → (∃ n, P n) ∨ ¬∃ n, P n

theorem cost (side : SeamSplit.Side zero zero (atom 1)) : LPO := by
  intro P d
  have s := RateMarkov.supply d
  have c := RateMarkov.cauchy P
  have lo : ∀ x, lt x zero → Lower (signal P) x := by
    intro x h
    have p := mulPos x.pos zero.pos
    exact ⟨_,p,0,fun _ a => CutMesh.right p (bounded a).1 (gapSep h)⟩
  have hi : ∀ y, lt (atom 1) y → Upper (signal P) y := by
    intro y h
    have p := mulPos (atom 1).pos y.pos
    exact ⟨_,p,0,fun _ a => CutMesh.left p (bounded a).2 (gapSep h)⟩
  have ne : ¬Upper (signal P) zero := by
    rintro ⟨k,h,n,t⟩
    obtain ⟨x,v⟩ := s n
    exact noLt (bounded v).1 (RelationalTail.pos h (t _ v))
  rcases (side _ _ (MetricChart.core s c) lo hi).resolve_left ne with l|r
  · obtain ⟨k,h,n,t⟩ := l
    obtain ⟨x,v⟩ := s n
    have e := RelationalTail.pos h (t _ v)
    rcases v with ⟨_,_,⟨_,rfl⟩|⟨j,_,f,_⟩⟩
    · exact False.elim (noLt (refl _) e)
    exact .inl ⟨j,f.1⟩
  apply Or.inr
  intro e
  obtain ⟨k,h,b⟩ := RateMarkov.event d e
  have g : SignedQuotient.Apart (signal P) (NamedGraph.constant zero) :=
    ⟨k,h,fun h => b (NamedContinuity.reverse h)⟩
  exact ((SignedQuotient.direction s c).mp g).elim r.1 ne

#print axioms bounded
#print axioms cost
end SideCost
