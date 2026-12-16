import LogInverseLocated0340
import SpikePost
set_option autoImplicit false
namespace CoefficientPole.LogInverseGlobalTests0340
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open WindowOscillation (InWindow)
open RelationalTail (Lower Upper)
open EndpointMotion (add)
open AdjacentSplice (Same)
open LogPositivity0335 (interval)
open LogInverseCut0340 (a b L U below above aWindow bWindow inputAboveOne)
open SignedOrderCore (weak)

private theorem zeroAdd (q : Value) : Same (add (atom 0) q) q := by
  simp [Same,add,AdjacentSplice.plus,atom]

private theorem lt_le {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  open SignedOrderCore PairArithmetic in
  have f := ltScale z.pos p
  open SignedOrderCore PairArithmetic in
  have g := scale x.pos q
  open SignedOrderCore PairArithmetic in
  apply ltUnscale y.pos
  open SignedOrderCore PairArithmetic in
  simp only [slide,timesComm,switch] at f g ⊢
  exact Int.lt_of_lt_of_le f g

theorem upperBack {x y h : Value} (X : lt (atom 1) x) (XY : lt x y)
    (H : Upper (interval (atom 1) y) h) : Upper (interval (atom 1) x) h := by
  have A : 0<(atom 1).v := by decide
  have XP := ReciprocalOrder0330.pointPositive A (weak X)
  have C := (LogPositivity0335.cocycle A X XY).2 h
  obtain ⟨q,r,Q,R,E⟩ := C.2.mp H
  have V := LogPositivity0335.positiveArea XP XY
  have RS := (ReciprocalIntegrable0335.ready XP XY).1
  have RP := CutShape.separated RS V R
  have T := GaugeReplay.carryLt (zeroAdd q) rfl
    (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.strict_add RP q)
  rw [FamilyFTC.sym r q] at T
  exact CutShape.upper_closed (Spike.Stack.transV (weak T) (weak E)) Q

theorem lowerForward {x y h : Value} (X : lt (atom 1) x) (XY : lt x y)
    (H : Lower (interval (atom 1) x) h) : Lower (interval (atom 1) y) h := by
  have A : 0<(atom 1).v := by decide
  have XP := ReciprocalOrder0330.pointPositive A (weak X)
  obtain ⟨q,Q,T⟩ := CutShape.lower_round H
  have V := LogPositivity0335.positiveArea XP XY
  exact ((LogPositivity0335.cocycle A X XY).2 h).1.mpr
    ⟨q,atom 0,T,V,GaugeReplay.carryLt rfl (by rw [FamilyFTC.sym q (atom 0)]; exact (zeroAdd q).symm) Q⟩

private theorem contradictory {x : Value} (X : lt (atom 1) x) (L0 : below x) (U0 : above x) : False := by
  obtain ⟨S,C⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) X
  exact (MetricChart.core S C).apart _ U0 L0

theorem allPositiveL {x : Value} (X : lt (atom 1) x) : L x ↔ below x := by
  constructor
  · rintro (F|⟨_,F⟩)
    · exact upperBack X F LogHeightBracket0335.unitBracket.1
    · exact F
  · intro H
    by_cases XA : lt x a
    · exact .inl XA
    have AX : le a x := Int.le_of_not_gt XA
    by_cases BX : lt b x
    · exact (contradictory X H (lowerForward (inputAboveOne bWindow) BX LogHeightBracket0335.unitBracket.2)).elim
    · exact .inr ⟨⟨AX,Int.le_of_not_gt BX⟩,H⟩

theorem allPositiveU {x : Value} (X : lt (atom 1) x) : U x ↔ above x := by
  constructor
  · rintro (F|⟨_,F⟩)
    · exact lowerForward (inputAboveOne bWindow) F LogHeightBracket0335.unitBracket.2
    · exact F
  · intro H
    by_cases BX : lt b x
    · exact .inl BX
    have XB : le x b := Int.le_of_not_gt BX
    by_cases XA : lt x a
    · exact (contradictory X (upperBack X XA LogHeightBracket0335.unitBracket.1) H).elim
    · exact .inr ⟨⟨Int.le_of_not_gt XA,XB⟩,H⟩

#print axioms upperBack
#print axioms lowerForward
#print axioms allPositiveL
#print axioms allPositiveU
end CoefficientPole.LogInverseGlobalTests0340
