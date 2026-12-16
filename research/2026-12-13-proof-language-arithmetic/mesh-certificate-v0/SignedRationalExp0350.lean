import LogReciprocity0350
import ReciprocalCutPoint0350
import DeductiveExp0350
set_option autoImplicit false
namespace CoefficientPole.SignedRationalExp0350
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point rat less)
open MovingWindow (atom)
open OrientedCut (neg reverse)
open RationalProgram (inv)
open RelationalTail (Lower Upper Supply Cauchy Sep)
open NamedGraph (constant Agree)
open SignedOrderCore (weak mulPos)
open LogReciprocity0350 (log)
open LogPositivity0335 (interval)
open AdjacentSplice (Same)
open WindowSlope (le)

private theorem gap {a b : Value} (H : lt a b) : Sep (a.d*b.d) a b := by
  have P : 1≤b.v*a.d-a.v*b.d := (SignedOrderCore.gap _ _).mp H
  simpa only [Int.mul_one] using Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (mulPos a.pos b.pos))

private theorem constUpper {a b : Value} (H : lt a b) : Upper (constant a) b := by
  refine ⟨a.d*b.d,mulPos a.pos b.pos,0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact gap H

private theorem constLower {a b : Value} (H : lt a b) : Lower (constant b) a := by
  refine ⟨a.d*b.d,mulPos a.pos b.pos,0,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact gap H

private theorem logCore {x : Value} (X : 0<x.v) : CutAudit.Core (Lower (log x)) (Upper (log x)) :=
  let P := LogReciprocity0350.ready X
  MetricChart.core P.1 P.2

private theorem belowZero {x : Value} (X : 0<x.v) (P : lt x (atom 1)) : Upper (log x) (atom 0) := by
  rw [LogReciprocity0350.below P]
  exact OrientedCut.upper.mpr (LogPositivity0335.positiveArea X P)

private theorem aboveZero {x : Value} (P : lt (atom 1) x) : Lower (log x) (atom 0) := by
  rw [LogReciprocity0350.above P]
  exact LogPositivity0335.logPositive P

theorem positiveTests (h : Value) (H : 0<h.v) {x : Value} (X : 0<x.v) :
    ((DeductiveExp0350.exp h H).L x ↔ Upper (log x) h) ∧
    ((DeductiveExp0350.exp h H).U x ↔ Lower (log x) h) := by
  let E := DeductiveExp0350.exp h H
  by_cases P : lt (atom 1) x
  · rw [LogReciprocity0350.above P]
    exact ⟨LogInverseBracket0350.allL (DeductiveExp0350.bracket h H) P,
      LogInverseBracket0350.allU (DeductiveExp0350.bracket h H) P⟩
  have W : le x (atom 1) := Int.le_of_not_gt P
  have L : E.L x := CutAudit.down E.core W (CutHost.left.mp (DeductiveExp0350.positive h H))
  have B : lt (atom 0) h := by simpa [lt,atom] using H
  have U : Upper (log x) h := by
    by_cases Q : lt x (atom 1)
    · exact CutAudit.up (logCore X) (weak B) (belowZero X Q)
    have S : Same x (atom 1) := Int.le_antisymm W (Int.le_of_not_gt Q)
    rw [LogReciprocity0350.one S]
    exact constUpper B
  exact ⟨⟨fun _ => U,fun _ => L⟩,
    ⟨fun R => False.elim (E.core.apart _ L R),fun R => False.elim ((logCore X).apart _ R U)⟩⟩

theorem zeroTests {h x : Value} (H : h.v=0) (X : 0<x.v) :
    ((rat (atom 1)).L x ↔ Upper (log x) h) ∧ ((rat (atom 1)).U x ↔ Lower (log x) h) := by
  have L : le (atom 0) h := by simp [le,atom,H]
  have U : le h (atom 0) := by simp [le,atom,H]
  have P (Y : lt x (atom 1)) : Upper (log x) h := CutAudit.up (logCore X) L (belowZero X Y)
  have Q (Y : lt (atom 1) x) : Lower (log x) h := CutAudit.down (logCore X) U (aboveZero Y)
  by_cases A : lt x (atom 1)
  · exact ⟨⟨fun _ => P A,fun _ => A⟩,
      ⟨fun B => False.elim (Int.not_le_of_gt A (weak B)),fun B => False.elim ((logCore X).apart _ B (P A))⟩⟩
  by_cases B : lt (atom 1) x
  · exact ⟨⟨fun D => False.elim (A D),fun D => False.elim ((logCore X).apart _ (Q B) D)⟩,
      ⟨fun _ => Q B,fun _ => B⟩⟩
  have S : Same x (atom 1) := Int.le_antisymm (Int.le_of_not_gt B) (Int.le_of_not_gt A)
  have R := LogReciprocity0350.one S
  have P0 : ¬Upper (log x) h := by
    rw [R]
    rintro ⟨k,K,n,N⟩
    have E := RelationalTail.pos K (N (atom 0) ⟨n,Nat.le_refl _,rfl⟩)
    simp [lt,atom,H] at E
  have Q0 : ¬Lower (log x) h := by
    rw [R]
    rintro ⟨k,K,n,N⟩
    have E := RelationalTail.pos K (N (atom 0) ⟨n,Nat.le_refl _,rfl⟩)
    simp [lt,atom,H] at E
  exact ⟨⟨fun D => False.elim (A D),fun D => False.elim (P0 D)⟩,
    ⟨fun D => False.elim (B D),fun D => False.elim (Q0 D)⟩⟩

private theorem oppositePos {h : Value} (H : h.v<0) : 0<(neg h).v := Int.neg_pos_of_neg H

private theorem upperBoundPos (h : Value) (H : 0<h.v) : 0<(DeductiveExp0350.right h).v :=
  ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (weak (DeductiveExp0350.rightPositive h H))

def negative (h : Value) (H : h.v<0) : Point :=
  let k := neg h
  let K := oppositePos H
  ReciprocalCutPoint0350.point (a:=atom 1) (b:=DeductiveExp0350.right k)
    (by decide) (upperBoundPos k K)
    (CutHost.left.mp (DeductiveExp0350.positive k K)) (DeductiveExp0350.tests k K).right

theorem negativeTests (h : Value) (H : h.v<0) {x : Value} (X : 0<x.v) :
    ((negative h H).L x ↔ Upper (log x) h) ∧ ((negative h H).U x ↔ Lower (log x) h) := by
  let k := neg h
  have K := oppositePos H
  have XP := ReciprocalOrder0330.invPositive X
  have T := positiveTests k K XP
  have E := LogReciprocity0350.reciprocal X
  let A := (LogReciprocity0350.ready XP).1
  let B := OrientedCut.supply (LogReciprocity0350.ready X).1
  have F := FixedSorted.both A B E k
  have L : (negative h H).L x ↔ (DeductiveExp0350.exp k K).U (inv x) :=
    ReciprocalCutPoint0350.lower (by decide) (upperBoundPos k K)
      (CutHost.left.mp (DeductiveExp0350.positive k K)) (DeductiveExp0350.tests k K).right X
  have U : (negative h H).U x ↔ (DeductiveExp0350.exp k K).L (inv x) :=
    ReciprocalCutPoint0350.upper (by decide) (upperBoundPos k K)
      (CutHost.left.mp (DeductiveExp0350.positive k K)) (DeductiveExp0350.tests k K).right X
  exact ⟨L.trans (T.2.trans (F.1.trans OrientedCut.lower)),
    U.trans (T.1.trans (F.2.trans OrientedCut.upper))⟩

def exp (h : Value) : Point :=
  if p : 0<h.v then DeductiveExp0350.exp h p
  else if n : h.v<0 then negative h n else rat (atom 1)

theorem exactTests (h x : Value) (X : 0<x.v) :
    ((exp h).L x ↔ Upper (log x) h) ∧ ((exp h).U x ↔ Lower (log x) h) := by
  unfold exp
  split
  · rename_i H
    exact positiveTests h H X
  · rename_i P
    split
    · rename_i H
      exact negativeTests h H X
    · rename_i N
      exact zeroTests (Int.le_antisymm (Int.le_of_not_gt P) (Int.le_of_not_gt N)) X

#print axioms positiveTests
#print axioms zeroTests
#print axioms negativeTests
#print axioms exp
#print axioms exactTests
end CoefficientPole.SignedRationalExp0350

