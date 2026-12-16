import GenericUniformFTC0430
import ExponentialNegation0410
import ProductSecant0430
set_option autoImplicit false

namespace CoefficientPole.ExpReflectedDerivative0435
open ModulusZone (Value)
open CutHost (Point less rat sub name)
open OrientedCut (neg reverse)
open MovingWindow (atom Near)
open RelationalTail (Family Late Lower Upper)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open RealGrid (guess)
open AdjacentSplice (Same)
open WindowSlope (area)
open CoefficientPole.CompletedExpCut0400 (exp)
open GenericUniformFTC0430 (UniformDerivative secant)
open ExpUniform0420 (HeightWindow)
local notation "rate" => SignedQuotient.rate

def reflect (T : Point) : Point := sub (rat (atom 0)) T
def reflectedExp (T : Point) : Point := exp (reflect T)
def derivativeGraph (T V : Point) : Prop := V = reflect (reflectedExp T)

private theorem double {j : Int} (J : 0<j) : 0<2*j := Int.mul_pos (by decide) J

theorem reflectName (T : Point) : Agree (reverse (guess T)) (guess (reflect T)) := by
  have N := CutHost.name_exact T
  have M := CutHost.name_exact (reflect T)
  have E := CompletedExpContinuity0415.nameGuess T
  have R := OrientedCompletedIncrement0225.reverseAgree (show Agree (guess T) (name T) from ⟨E.2,E.1⟩)
  exact NamedGraph.trans M.1
    (NamedGraph.trans (OrientedCut.supply N.1) R (ExponentialNegation0410.reverseHeight T))
    (CompletedExpContinuity0415.nameGuess (reflect T))

theorem tests (T : Point) (p : Value) :
    ((reflect T).L (neg p) ↔ T.U p) ∧ ((reflect T).U (neg p) ↔ T.L p) := by
  have E := FixedSorted.both (OrientedCut.supply (RealGrid.supply T))
    (RealGrid.supply (reflect T)) (reflectName T) (neg p)
  exact ⟨((RealGrid.tests (reflect T) (neg p)).1.symm.trans E.1.symm).trans
      (OrientedCut.lower.trans (RealGrid.tests T p).2),
    ((RealGrid.tests (reflect T) (neg p)).2.symm.trans E.2.symm).trans
      (OrientedCut.upper.trans (RealGrid.tests T p).1)⟩

theorem strict {A B : Point} (AB : less A B) : less (reflect B) (reflect A) := by
  obtain ⟨p,U,L⟩ := AB
  exact ⟨neg p,(tests B p).2.mpr L,(tests A p).1.mpr U⟩

theorem window {l u : Value} {T : Point} (W : HeightWindow l u T) :
    HeightWindow (neg u) (neg l) (reflect T) :=
  ⟨fun H => W.2 (CutHost.left.mpr ((tests T u).2.mp (CutHost.right.mp H))),
    fun H => W.1 (CutHost.right.mpr ((tests T l).1.mp (CutHost.left.mp H)))⟩

theorem reverseClose {F G : Family} {j : Int} (H : Close j F G) :
    Close j (reverse F) (reverse G) := by
  obtain ⟨n,N⟩ := H
  refine ⟨n,fun x y X Y => ?_⟩
  obtain ⟨a,A,rfl⟩ := OrientedCut.late.mp X
  obtain ⟨b,B,rfl⟩ := OrientedCut.late.mp Y
  exact ⟨fun h => (N a b A B).2 (OrientedCut.reflected.mp h),
    fun h => (N a b A B).1 (OrientedCut.reflected.mp h)⟩

theorem reflectClose {A B : Point} {k : Int} (K : 0<k)
    (C : Close (2*(2*k)) (guess A) (guess B)) :
    Close k (guess (reflect A)) (guess (reflect B)) := by
  have KA := double K
  have KB := double KA
  have CA := NamedContinuity.close_of_agree (reflectName A) KB
  have CB := NamedContinuity.close_of_agree (reflectName B) KA
  have E := NamedContinuity.join (OrientedCut.supply (RealGrid.supply A))
    (NamedContinuity.reverse CA) (reverseClose C)
  exact NamedContinuity.join (OrientedCut.supply (RealGrid.supply B)) E CB

private theorem areaNeg (x y z : Value) : area (neg x) (neg y) (neg z) = area x y z := by
  have E : AdjacentSplice.delta (neg y) (neg x) = -(AdjacentSplice.delta y x) := by
    change (-y.v)*x.d-(-x.v)*y.d= -(y.v*x.d-x.v*y.d)
    rw [Int.neg_mul,Int.neg_mul,Int.neg_sub]
    omega
  unfold area
  rw [E]
  simp only [neg,Int.neg_mul_neg]

private theorem apartNeg {x y : Value} (H : ¬Same x y) : ¬Same (neg x) (neg y) := by
  intro E
  apply H
  change -x.v*y.d = -y.v*x.d at E
  exact Int.neg_inj.mp (by simpa only [Int.neg_mul] using E)

/-- Reflecting only the input abscissae negates every exact slope
    reading, before any passage to the limit or choice of cutoff. -/
theorem reflectedLate {X F Y G : Family} {i : Nat} {z : Value} :
    Late (rate (reverse X) F (reverse Y) G) i z ↔ Late (reverse (rate X F Y G)) i z := by
  rw [SignedQuotient.late,OrientedCut.late]
  constructor
  · rintro ⟨x,f,y,g,X,F,Y,G,H,E⟩
    obtain ⟨a,A,rfl⟩ := OrientedCut.late.mp X
    obtain ⟨b,B,rfl⟩ := OrientedCut.late.mp Y
    refine ⟨neg z,SignedQuotient.late.mpr ⟨a,f,b,g,A,F,B,G,?_,?_⟩,(OrientedCut.involution z).symm⟩
    · intro K
      exact H (show Same (neg a) (neg b) by
        simpa only [Same,neg,Int.neg_mul] using congrArg (fun x : Int => -x) K)
    · rw [←areaNeg a b (neg z),OrientedCut.involution]
      exact E
  · rintro ⟨w,W,rfl⟩
    obtain ⟨x,f,y,g,X,F,Y,G,H,E⟩ := SignedQuotient.late.mp W
    exact ⟨neg x,f,neg y,g,OrientedCut.late.mpr ⟨x,X,rfl⟩,F,
      OrientedCut.late.mpr ⟨y,Y,rfl⟩,G,apartNeg H,by rw [areaNeg]; exact E⟩

theorem secantRecode {A B : Point} (AB : less A B) :
    Agree (ActualExpDerivative0415.secant (reflect A) (reflect B))
      (reverse (secant reflectedExp A B)) := by
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have XA := RealGrid.ready (reflect A)
  have XB := RealGrid.ready (reflect B)
  have FA := RealGrid.ready (reflectedExp A)
  have FB := RealGrid.ready (reflectedExp B)
  have AR : Ready (reverse (guess A)) := ⟨OrientedCut.supply RA.1,OrientedCut.cauchy RA.2⟩
  have BR : Ready (reverse (guess B)) := ⟨OrientedCut.supply RB.1,OrientedCut.cauchy RB.2⟩
  have A0 := reflectName A
  have B0 := reflectName B
  have E := SignedSecantRecode0415.either XA FA XB FB AR FA BR FB
    (.inr (WindowRate.wide (strict AB))) ⟨A0.2,A0.1⟩ ⟨FA.2,FA.2⟩ ⟨B0.2,B0.1⟩ ⟨FB.2,FB.2⟩
  constructor
  · intro k K
    obtain ⟨i,I⟩ := E.1 k K
    exact ⟨i,fun x y X Y => I x y X (reflectedLate.mpr Y)⟩
  · intro k K
    obtain ⟨i,I⟩ := E.2 k K
    exact ⟨i,fun x y X Y => I x y (reflectedLate.mpr X) Y⟩

theorem reverseRoundtrip {F : Family} (R : Ready F) : Agree (reverse (reverse F)) F := by
  have same {i : Nat} {x : Value} :
      Late (reverse (reverse F)) i x ↔ Late F i x := by
    constructor
    · rintro H
      obtain ⟨u,U,rfl⟩ := OrientedCut.late.mp H
      obtain ⟨v,V,rfl⟩ := OrientedCut.late.mp U
      rwa [OrientedCut.involution]
    · intro X
      exact OrientedCut.late.mpr ⟨neg x,OrientedCut.late.mpr ⟨x,X,rfl⟩,(OrientedCut.involution x).symm⟩
  constructor <;> intro k K <;> obtain ⟨i,I⟩ := R.2 k K
  · exact ⟨i,fun x y X Y => I x y (same.mp X) Y⟩
  · exact ⟨i,fun x y X Y => I x y X (same.mp Y)⟩

theorem uniform (l u : Value) : UniformDerivative derivativeGraph reflectedExp l u := by
  intro j J
  have J2 := double J
  have J4 := double J2
  obtain ⟨m,M,D⟩ := ExpSecantUniform0420.uniform (neg u) (neg l) J4
  refine ⟨_,double (double M),fun T A B V HT HA HB AB GV CA CB => ?_⟩
  change V = reflect (reflectedExp T) at GV
  subst V
  have C := D (reflect T) (reflect A) (reflect B) (window HT) (window HA) (window HB)
    (.inr (strict AB)) (reflectClose M CA) (reflectClose M CB)
  have F := reverseClose C
  have T0 := NamedContinuity.close_of_agree (reflectName (reflectedExp T)) J4
  have S := ProductSecant0430.readyRate (RealGrid.ready A) (RealGrid.ready (reflectedExp A))
    (RealGrid.ready B) (RealGrid.ready (reflectedExp B)) (.inl (WindowRate.wide AB))
  have R := OrientedCompletedIncrement0225.reverseAgree (secantRecode AB)
  have E := NamedGraph.trans (OrientedCut.supply (OrientedCut.supply S.1)) R (reverseRoundtrip S)
  have U := NamedContinuity.close_of_agree E J2
  have G := NamedContinuity.join (OrientedCut.supply (RealGrid.supply (reflectedExp T)))
    (NamedContinuity.reverse T0) F
  have SR := ProductSecant0430.readyRate (RealGrid.ready (reflect A)) (RealGrid.ready (reflectedExp A))
    (RealGrid.ready (reflect B)) (RealGrid.ready (reflectedExp B)) (.inr (WindowRate.wide (strict AB)))
  exact NamedContinuity.join (OrientedCut.supply SR.1) G U

#print axioms reflectName
#print axioms reflectedLate
#print axioms secantRecode
#print axioms uniform
end CoefficientPole.ExpReflectedDerivative0435
