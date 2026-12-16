import CompletedExpRational0400
set_option autoImplicit false
namespace CoefficientPole.CompletedExpOrder0400
open ModulusZone (Value)
open MovingWindow (atom)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open RelationalTail (Lower Upper)
open OrientedCut (neg reverse)
open RationalProgram (inv)
open LogReciprocity0350 (log)
open CompletedExpCut0400 (exp)
open SignedOrderCore (weak)
local notation "expQ" => SignedRationalExp0350.exp

private theorem eqPositive (h : Value) (H : 0<h.v) :
    expQ h = DeductiveExp0350.exp h H := dif_pos H

private theorem eqNegative (h : Value) (H : h.v<0) :
    expQ h = SignedRationalExp0350.negative h H := by
  unfold SignedRationalExp0350.exp
  rw [dif_neg (by omega : ¬0<h.v),dif_pos H]

private theorem eqZero (h : Value) (H : h.v=0) : expQ h = rat (atom 1) := by
  unfold SignedRationalExp0350.exp
  rw [dif_neg (by rw [H]; exact Int.lt_irrefl _),dif_neg (by rw [H]; exact Int.lt_irrefl _)]

private theorem aboveOne (h : Value) (H : 0<h.v) : less (rat (atom 1)) (expQ h) := by
  rw [eqPositive h H]
  exact DeductiveExp0350.positive h H

private theorem belowOne (h : Value) (H : h.v<0) : less (expQ h) (rat (atom 1)) := by
  rw [eqNegative h H]
  have E := NegativeExpRepresented0350.bounds h H
  exact CutHost.right.mpr (CutAudit.up (SignedRationalExp0350.negative h H).core (weak E.2.2) E.2.1)

private theorem negativeStrict {g h : Value} (G : g.v<0) (H : h.v<0) (GH : lt g h) :
    less (expQ g) (expQ h) := by
  have PG : 0<(neg g).v := Int.neg_pos_of_neg G
  have PH : 0<(neg h).v := Int.neg_pos_of_neg H
  have HG : lt (neg h) (neg g) := by
    change -h.v*g.d < -g.v*h.d
    rw [Int.neg_mul,Int.neg_mul]
    exact Int.neg_lt_neg GH
  obtain ⟨p,P,Q⟩ := DeductiveExp0350.strict PH PG HG
  have HP : lt (atom 1) p :=
    CutAudit.separated (DeductiveExp0350.exp (neg h) PH).core
      (CutHost.left.mp (DeductiveExp0350.positive (neg h) PH)) P
  have PP := ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (weak HP)
  have IP := ReciprocalOrder0330.invPositive PP
  have A := (SignedRationalExp0350.positiveTests (neg g) PG PP).1.mp Q
  have B := (SignedRationalExp0350.positiveTests (neg h) PH PP).2.mp P
  have PS := (LogReciprocity0350.ready PP).1
  have IS := (LogReciprocity0350.ready IP).1
  have C := LogReciprocity0350.reciprocal PP
  refine ⟨inv p, (SignedRationalExp0350.exactTests g (inv p) IP).2.mpr ?_,
    (SignedRationalExp0350.exactTests h (inv p) IP).1.mpr ?_⟩
  · exact (FixedSorted.both IS (OrientedCut.supply PS) C g).1.mpr (by simpa only [OrientedCut.involution] using OrientedCut.lower.mpr A)
  · exact (FixedSorted.both IS (OrientedCut.supply PS) C h).2.mpr (by simpa only [OrientedCut.involution] using OrientedCut.upper.mpr B)

theorem rationalStrict {g h : Value} (GH : lt g h) : less (expQ g) (expQ h) := by
  by_cases G : 0<g.v
  · have H := ReciprocalOrder0330.pointPositive G (weak GH)
    rw [eqPositive g G,eqPositive h H]
    exact DeductiveExp0350.strict G H GH
  · by_cases H : h.v<0
    · have G0 : g.v<0 := Int.lt_of_not_ge (fun N =>
        Int.not_le_of_gt GH (Int.le_trans (Int.le_of_lt (Int.mul_neg_of_neg_of_pos H g.pos))
          (Int.mul_nonneg N (Int.le_of_lt h.pos))))
      exact negativeStrict G0 H GH
    · by_cases G0 : g.v<0
      · by_cases H0 : 0<h.v
        · exact CutHost.trans (belowOne g G0) (aboveOne h H0)
        · rw [eqZero h (Int.le_antisymm (Int.le_of_not_gt H0) (Int.le_of_not_gt H))]
          exact belowOne g G0
      · rw [eqZero g (Int.le_antisymm (Int.le_of_not_gt G) (Int.le_of_not_gt G0))]
        have D : h.v≠0 := fun E => by
          have F := GH
          change g.v*h.d<h.v*g.d at F
          rw [Int.le_antisymm (Int.le_of_not_gt G) (Int.le_of_not_gt G0),E,
            Int.zero_mul,Int.zero_mul] at F
          exact Int.lt_irrefl _ F
        exact aboveOne h (by omega)

theorem strict {T S : Point} (H : less T S) : less (exp T) (exp S) := by
  obtain ⟨r,R,W⟩ := H
  obtain ⟨q,Q,L⟩ := T.core.right r R
  obtain ⟨p,P,V⟩ := rationalStrict Q
  exact ⟨p,⟨q,L,P⟩,⟨r,W,V⟩⟩

theorem reflect {T S : Point} (H : less (exp T) (exp S)) : less T S := by
  obtain ⟨p,P,Q⟩ := H
  have E := CutAudit.separated (exp T).core (CutHost.left.mp (CompletedExpCut0400.positive T)) P
  have F : 0<p.v := by
    change 0*p.d<p.v*1 at E
    simpa only [Int.zero_mul,Int.mul_one] using E
  exact CutHost.trans ((CompletedExpCut0400.upperTest F).mp P) ((CompletedExpCut0400.lowerTest F).mp Q)

theorem order {T S : Point} : less (exp T) (exp S) ↔ less T S := ⟨reflect,strict⟩

private theorem noLessOfSame {T S : Point} (H : CutHost.Same T S) : ¬less T S := by
  rintro ⟨p,P,Q⟩
  exact T.core.apart p ((H p).1.mpr Q) P

theorem equalIff {T S : Point} : CutHost.Same (exp T) (exp S) ↔ CutHost.Same T S := by
  constructor
  · intro H
    apply CutHost.tight
    · exact fun L => noLessOfSame H (strict L)
    · exact fun L => noLessOfSame (fun p => ⟨(H p).1.symm,(H p).2.symm⟩) (strict L)
  · intro H
    apply CutHost.tight
    · exact fun L => noLessOfSame H (reflect L)
    · exact fun L => noLessOfSame (fun p => ⟨(H p).1.symm,(H p).2.symm⟩) (reflect L)

#print axioms rationalStrict
#print axioms order
#print axioms equalIff
end CoefficientPole.CompletedExpOrder0400
