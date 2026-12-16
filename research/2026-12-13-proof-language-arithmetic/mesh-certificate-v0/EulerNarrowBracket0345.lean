import DeductiveEuler0340
set_option autoImplicit false
namespace CoefficientPole.EulerNarrowBracket0345
open ModulusZone (Value)
open MovingWindow (atom Near)
open CutAudit (lt)
open WindowSlope (le)
open RelationalTail (Sep Lower Upper)
open CutHost (less rat)
open DeductiveEuler0340 (e)
open LogInverseCut0340 (below above)
open SignedOrderCore (weak refl)

theorem narrow {k : Int} (K : 0<k) :
    ∃ p q, le (atom 2) p ∧ e.L p ∧ e.U q ∧ le q (atom 3) ∧ Near k p q := by
  have P := CutHost.left.mp DeductiveEuler0340.twoThree.1
  have Q := CutHost.right.mp DeductiveEuler0340.twoThree.2
  obtain ⟨x,y,X,Y,D⟩ := CutMesh.narrow e.core P Q K
  have L : ∃ p, le (atom 2) p ∧ e.L p ∧ le x p := by
    by_cases H : le (atom 2) x
    · exact ⟨x,H,X,refl _⟩
    · exact ⟨atom 2,refl _,P,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  have U : ∃ q, e.U q ∧ le q (atom 3) ∧ le q y := by
    by_cases H : le y (atom 3)
    · exact ⟨y,Y,H,refl _⟩
    · exact ⟨atom 3,Q,refl _,Int.le_of_lt (Int.lt_of_not_ge H)⟩
  obtain ⟨p,PL,PP,XP⟩ := L
  obtain ⟨q,QQ,QU,QY⟩ := U
  have A := CutAudit.separated e.core PP QQ
  exact ⟨p,q,PL,PP,QQ,QU,fun H => D (CutMesh.left K XP (CutMesh.right K QY H)),
    fun H => Int.not_le_of_gt (RelationalTail.pos K H) (weak A)⟩

/-- Fully rational, two-sided log-height tests at arbitrarily narrow
    brackets. No prior value of log(e) is used. -/
theorem logged {k : Int} (K : 0<k) :
    ∃ p q, lt (atom 1) p ∧ le (atom 2) p ∧ e.L p ∧ e.U q ∧ le q (atom 3) ∧
      le q (atom 8) ∧ lt p q ∧ Near k p q ∧ below p ∧ above q := by
  obtain ⟨p,q,P,X,Y,Q,N⟩ := narrow K
  have A : lt (atom 1) p := TubePatch.smaller (by decide : lt (atom 1) (atom 2)) P
  have B := CutAudit.separated e.core X Y
  have C : lt (atom 1) q := TubePatch.smaller A (weak B)
  exact ⟨p,q,A,P,X,Y,Q,Spike.Stack.transV Q (by change (3:Int)*1≤8*1; decide),B,N,
    (DeductiveEuler0340.rationalBelow A).mp (CutHost.left.mpr X),
    (DeductiveEuler0340.rationalAbove C).mp (CutHost.right.mpr Y)⟩

#print axioms narrow
#print axioms logged
end CoefficientPole.EulerNarrowBracket0345
