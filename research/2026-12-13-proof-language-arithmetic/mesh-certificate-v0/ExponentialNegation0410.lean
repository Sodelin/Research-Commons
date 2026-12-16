import ExponentialQuotient0410
set_option autoImplicit false
namespace CoefficientPole.ExponentialNegation0410
open ModulusZone (Value)
open MovingWindow (atom)
open CutHost (Point rat sub name)
open RelationalTail (Family Late Supply Cauchy)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open OrientedCut (reverse)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph integrable)
open CompletedDeductiveExp0400 (exp)
open CompletedLogQuotient0410 (inverse reverseOn)
open CutAudit (lt)
open ClosureTag (Inside)
open ProductChart0405 (insideFromCuts)

private theorem constReady (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,?_⟩⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ T
  exact Int.lt_irrefl _ (RelationalTail.pos J T)

theorem constRat (x : Value) : Agree (constant x) (name (rat x)) :=
  CutHost.agree (constReady x).1
    (RationalAnchor.strict (q:=x) (fun n => ⟨x,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) (constReady x).2)

theorem zeroLate (F : Family) (n : Nat) (w : Value) :
    Late (difference (constant (atom 0)) F) n w ↔ Late (reverse F) n w := by
  rw [PrimitiveIncrement.late,OrientedCut.late]
  constructor
  · rintro ⟨_,v,⟨_,_,rfl⟩,V,rfl⟩
    exact ⟨v,V,Spike.Stack.ze _⟩
  · rintro ⟨v,V,rfl⟩
    exact ⟨atom 0,v,⟨n,Nat.le_refl _,rfl⟩,V,(Spike.Stack.ze _).symm⟩

theorem zeroMinus (F : Family) (C : Cauchy F) :
    Agree (difference (constant (atom 0)) F) (reverse F) := by
  have V := OrientedCut.cauchy C
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := V j J
  · exact ⟨n,fun x y X Y => N x y ((zeroLate F n x).mp X) Y⟩
  · exact ⟨n,fun x y X Y => N x y X ((zeroLate F n y).mp Y)⟩

theorem reverseHeight (T : Point) :
    Agree (reverse (name T)) (name (sub (rat (atom 0)) T)) := by
  have N := CutHost.name_exact T
  have Z := CutHost.name_exact (rat (atom 0))
  have R := zeroMinus (name T) N.2.1
  have P := PrimitiveIncrement.congr (constRat (atom 0)) (show Agree (name T) (name T) from ⟨N.2.1,N.2.1⟩)
  exact NamedGraph.trans (PrimitiveIncrement.supply Z.1 N.1)
    (NamedGraph.trans (PrimitiveIncrement.supply (constReady (atom 0)).1 N.1) ⟨R.2,R.1⟩ P)
    (ExponentialQuotient0410.heightDifference (rat (atom 0)) T)

/-- At an arbitrary completed height, negating the height is exactly
    taking the reciprocal of its represented exponential. -/
theorem expNeg (T : Point) {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v)
    (L : (exp T).L l) (U : (exp T).U u) :
    CutHost.Same (exp (sub (rat (atom 0)) T)) (inverse L0 U0 L U) := by
  obtain ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,R⟩ := ProductReciprocal0405.reverseLog L0 U0 L U
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HX := insideFromCuts XL XU
  let HY := insideFromCuts YL YU
  have S := OrientedCut.supply (LogSeamCuts0345.ready (integrable A AB) O HX).1
  have T0 := CutHost.name_exact T
  have H := ExponentialProduct0405.rateOn A AB O HX (CompletedDeductiveExp0400.every T)
  have E := NamedGraph.trans (OrientedCut.supply T0.1)
    (NamedGraph.trans S R (OrientedCompletedIncrement0225.reverseAgree H)) (reverseHeight T)
  exact CompletedDeductiveExp0400.unique (CompletedDeductiveExp0400.every (sub (rat (atom 0)) T)) ⟨a,b,A,AB,O,HY,E⟩

#print axioms zeroLate
#print axioms reverseHeight
#print axioms expNeg
end CoefficientPole.ExponentialNegation0410
