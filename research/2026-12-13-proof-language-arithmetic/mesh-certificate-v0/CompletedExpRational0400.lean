import CompletedExpCut0400
set_option autoImplicit false
namespace CoefficientPole.CompletedExpRational0400
open ModulusZone (Value)
open MovingWindow (atom)
open WindowSlope (le)
open CutHost (rat)
open CompletedExpCut0400 (exp)
local notation "expQ" => SignedRationalExp0350.exp

theorem agrees (h : Value) : CutHost.Same (exp (rat h)) (expQ h) := by
  intro p
  by_cases P : 0<p.v
  · have E := SignedRationalExp0350.exactTests h p P
    exact ⟨((CompletedExpCut0400.lowerTest (T:=rat h) P).trans CutHost.right).trans E.1.symm,
      ((CompletedExpCut0400.upperTest (T:=rat h) P).trans CutHost.left).trans E.2.symm⟩
  · have W : le p (atom 0) := by
      change p.v*1≤0*p.d
      have T := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt P) (by decide : (0:Int)≤1)
      rw [Int.zero_mul] at T ⊢
      exact T
    have L := CutAudit.down (exp (rat h)).core W (CutHost.left.mp (CompletedExpCut0400.positive (rat h)))
    obtain ⟨a,_,A,_,_,_,AH,_⟩ := CompletedHeightLogBracket0400.surrounds (rat h)
    have AQ := (SignedRationalExp0350.exactTests h a A).1.mpr (CutHost.right.mp AH)
    have OA : le (atom 0) a := by
      change 0*a.d ≤ a.v*1
      rw [Int.zero_mul]
      exact Int.mul_nonneg (Int.le_of_lt A) (by decide)
    have Q := CutAudit.down (expQ h).core (FamilyFTC.trans W OA) AQ
    exact ⟨⟨fun _ => Q,fun _ => L⟩,
      ⟨fun U => ((exp (rat h)).core.apart p L U).elim,fun U => ((expQ h).core.apart p Q U).elim⟩⟩

theorem atOne : CutHost.Same (exp (rat (atom 1))) DeductiveEuler0340.e := by
  intro p
  have R := agrees (atom 1) p
  have Q : SignedRationalExp0350.exp (atom 1) = DeductiveExp0350.exp (atom 1) (by decide) := by
    unfold SignedRationalExp0350.exp
    exact dif_pos (by decide)
  rw [Q] at R
  exact ⟨R.1.trans (DeductiveExp0350.atOne p).1,R.2.trans (DeductiveExp0350.atOne p).2⟩

#print axioms agrees
#print axioms atOne
end CoefficientPole.CompletedExpRational0400
