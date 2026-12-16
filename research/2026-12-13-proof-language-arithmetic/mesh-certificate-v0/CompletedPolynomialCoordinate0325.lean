import ControlledBranchSubstitution0325
set_option autoImplicit false
namespace CoefficientPole.CompletedPolynomialCoordinate0325
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree constant)
open WindowSlope (le)
open NamedContinuity (Center)
open NamedQuotient (name)
open NamedJointQuotient (pin)
open FiniteHornerModulus (eval)
open SignedOrderCore (positive mulPos)
open CompletedHornerArithmetic0055 (horner sum completed witness LateList productCauchy)
local notation "prod" => RealLinear.product
local notation "mval" => RealLinear.mul

private theorem constReady (x : Value) : Supply (constant x) ∧ Cauchy (constant x) :=
  let Z := BernsteinLocalMargin2140.rationalCenter (a:=x) (b:=x) (x:=x)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  ⟨Z.1,Z.2.1⟩

private theorem comm (x y : Value) : mval x y = mval y x := by
  have ext {u v : Value} (A : u.v=v.v) (B : u.d=v.d) : u=v := by
    cases u; cases v; cases A; cases B; rfl
  exact ext (Int.mul_comm _ _) (Int.mul_comm _ _)

private theorem swapped (F G : Family) : RealLinear.Reads G F (prod F G) := by
  constructor
  · rintro n v ⟨i,I,x,y,X,Y,rfl⟩
    exact ⟨y,x,lower_cutoff I Y,lower_cutoff I X,by rw [comm]; rfl⟩
  · intro n y x Y X
    exact ⟨n,Nat.le_refl _,x,y,X,Y,comm _ _⟩

private theorem prodAgree {A B C D : Family}
    (WA : Supply A ∧ Cauchy A) (WB : Supply B ∧ Cauchy B)
    (WC : Supply C ∧ Cauchy C) (WD : Supply D ∧ Cauchy D)
    (L : Agree A B) (R : Agree C D) : Agree (prod A C) (prod B D) := by
  have XL := RealLinear.center A C
  have XR := RealLinear.center B C
  have X : Agree (prod A C) (prod B C) :=
    ⟨RealLinear.compare XL XR WB.1 WB.2 WC.1 WC.2 L,
      RealLinear.compare XR XL WA.1 WA.2 WC.1 WC.2 ⟨L.2,L.1⟩⟩
  have YL := swapped B C
  have YR := swapped B D
  have Y : Agree (prod B C) (prod B D) :=
    ⟨RealLinear.compare YL YR WD.1 WD.2 WB.1 WB.2 R,
      RealLinear.compare YR YL WC.1 WC.2 WB.1 WB.2 ⟨R.2,R.1⟩⟩
  exact NamedGraph.trans (RealLinear.supply XR WB.1 WC.1) X Y

private theorem sumAgree {A B C D : Family} (L : Agree A B) (R : Agree C D) :
    Agree (sum A C) (sum B D) := by
  have close (j : Int) (J : 0<j) : MetricChart.Close j (sum A C) (sum B D) := by
    have J2 := mulPos (positive 1) J
    obtain ⟨i,I⟩ := NamedContinuity.close_of_agree L J2
    obtain ⟨s,S⟩ := NamedContinuity.close_of_agree R J2
    refine ⟨max i s,fun _ _ X Y => ?_⟩
    obtain ⟨a,c,AA,CC,rfl⟩ := JointTailTransfer.unpack X
    obtain ⟨b,d,BB,DD,rfl⟩ := JointTailTransfer.unpack Y
    have T := I a b (lower_cutoff (Nat.le_max_left ..) AA) (lower_cutoff (Nat.le_max_left ..) BB)
    have U := S c d (lower_cutoff (Nat.le_max_right ..) CC) (lower_cutoff (Nat.le_max_right ..) DD)
    exact ⟨CircleCompletion.joinNear T.1 U.1,CircleCompletion.joinNear T.2 U.2⟩
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := close j J
  · exact ⟨i,fun _ _ A B => (I _ _ A B).2⟩
  · exact ⟨i,fun _ _ A B => (I _ _ B A).1⟩

def polynomial (cs : List Value) (X : Family) : Family := horner X (cs.map constant)

theorem ready (cs : List Value) {X : Family} (SX : Supply X) (CX : Cauchy X) :
    Supply (polynomial cs X) ∧ Cauchy (polynomial cs X) := by
  apply completed SX CX
  intro f F
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp F
  exact constReady c

theorem recode (cs : List Value) {X Y : Family}
    (SX : Supply X) (CX : Cauchy X) (SY : Supply Y) (CY : Cauchy Y) (A : Agree X Y) :
    Agree (polynomial cs X) (polynomial cs Y) := by
  induction cs with
  | nil =>
    have Z := constReady (MovingWindow.atom 0)
    exact ⟨Z.2,Z.2⟩
  | cons c cs I =>
    have L := prodAgree ⟨SX,CX⟩ ⟨SY,CY⟩ (ready cs SX CX) (ready cs SY CY) A I
    have T := constReady c
    exact sumAgree L ⟨T.2,T.2⟩

private theorem constants (i : Nat) (cs : List Value) : LateList i (cs.map constant) cs := by
  induction cs with
  | nil => exact .nil
  | cons c cs I => exact .cons ⟨i,Nat.le_refl _,rfl⟩ I

/-- The chart-evaluator equals genuine completed Horner arithmetic.
    Completion can read each arithmetic occurrence independently;
    cofinal synchronized samples witness the equality, not its definition. -/
theorem exact (cs : List Value) {a b : Value} {X : Family}
    (O : le a b) (H : Center a b X) :
    Agree (name a b (fun x => eval x cs) X) (polynomial cs X) := by
  have HX := NamedJointQuotient.agreement (a:=a) (b:=b) H.1 H.2.1
  have SP := NamedJointQuotient.supply O H
  have CP := (NamedGraph.trans H.1 ⟨HX.2,HX.1⟩ HX).1
  have Q : Agree (name a b (fun x => eval x cs) X) (polynomial cs (pin a b X)) := by
    apply CofinalSameAgreement0215.agree
      (NamedQuotient.cauchy (FiniteQuotientModulus.horner cs) H.1) (ready cs SP CP).2
    intro i
    obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O H (positive i)
    have W : Late (pin a b X) i x := ⟨i,Nat.le_refl _,x,⟨XL,XU⟩,CX,rfl⟩
    exact ⟨eval x cs,eval x cs,⟨i,Nat.le_refl _,x,⟨XL,XU⟩,CX,rfl⟩,
      CompletedHornerArithmetic0055.witness W _ _ (constants i cs),rfl⟩
  exact NamedGraph.trans (ready cs SP CP).1 Q
    (recode cs SP CP H.1 H.2.1 ⟨HX.2,HX.1⟩)

#print axioms ready
#print axioms recode
#print axioms exact
end CoefficientPole.CompletedPolynomialCoordinate0325
