import BranchSubstitution0320
set_option autoImplicit false
namespace CoefficientPole.ControlledBranchSubstitution0325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RationalDensity (Graph Dense)
open RelationalTail (Family Supply Cauchy Upper Lower Sep)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open WindowSlope (le)
open CutAudit (lt)
open NamedQuotient (Controlled name)
open ControlledMapOrder0305 (Rate ReverseRate)
open NonlinearJointCompletion0305 (ApproxMap)
open SignedOrderCore (positive mulPos)
open DerivativeSeriesChart0155 (Chart)
open CompletedMeshSeam0320 (readings)
open OrderFreeValueIntegral0255 (integral)
open BranchSubstitution0320 (Ordered Separated BlockPush)

def MapRate (rev : Bool) (f : Value → Value) (a b : Value) : Prop :=
  if rev then ReverseRate f a b else Rate f a b

theorem restrictControl {f : Value → Value} {a b ca cb : Value}
    (H : Controlled f ca cb) (B : ∀ x, InWindow x a b → InWindow x ca cb) : Controlled f a b := by
  obtain ⟨m,M,R⟩ := H.bound
  refine ⟨⟨m,M,fun x y X Y => R x y (B x X) (B y Y)⟩,?_⟩
  intro j J
  obtain ⟨n,N,T⟩ := H.near j J
  exact ⟨n,N,fun x y u v X Y U V P Q =>
    T x y u v (B x X) (B y Y) (B u U) (B v V) P Q⟩

theorem widenCenter {X : Family} {a b ca cb : Value}
    (O : le a b) (H : Center a b X) (B : ∀ x, InWindow x a b → InWindow x ca cb) :
    Center ca cb X := by
  apply CompletedAffineEvaluate0255.centerFromApprox H.1 H.2.1
  intro j J
  obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O H J
  exact ⟨x,B x ⟨XL,XU⟩,CX⟩

/-- The same named endpoint can be evaluated on a branch or the broad
    source chart. Agreement uses branch samples, not eventual membership
    of every broader sample in the branch. Endpoints need not be interior. -/
theorem mapRestriction {f : Value → Value} {X : Family} {a b ca cb : Value}
    (O : le a b) (H : Controlled f ca cb) (HX : Center a b X)
    (B : ∀ x, InWindow x a b → InWindow x ca cb) :
    Agree (name a b f X) (name ca cb f X) := by
  apply CofinalSameAgreement0215.agree
    (NamedQuotient.cauchy (restrictControl H B) HX.1) (NamedQuotient.cauchy H HX.1)
  intro i
  obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O HX (positive i)
  exact ⟨_,_,⟨i,Nat.le_refl _,x,⟨XL,XU⟩,CX,rfl⟩,
    ⟨i,Nat.le_refl _,x,B x ⟨XL,XU⟩,CX,rfl⟩,rfl⟩

theorem approxRestriction {f : Value → Value} {X X' : Family} {a b ca cb : Value}
    (H : ApproxMap f ca cb X X') (B : ∀ x, InWindow x a b → InWindow x ca cb) :
    ApproxMap f a b X X' := by
  intro i
  obtain ⟨n,N⟩ := H i
  exact ⟨n,fun x X C => N x (B x X) C⟩

theorem ordered {rev : Bool} {f : Value → Value} {a b : Value} (R : MapRate rev f a b) :
    Ordered rev f a b := by
  intro u v U V H
  have K := mulPos u.pos v.pos
  have P : 1≤v.v*u.d-u.v*v.d := (SignedOrderCore.gap _ _).mp H
  have E : Sep (u.d*v.d) u v := by
    have Q := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt K)
    simpa only [Int.mul_one] using Q
  cases rev
  · obtain ⟨j,J,T⟩ := R _ K
    exact RelationalTail.pos J (T _ _ U V E)
  · obtain ⟨j,J,T⟩ := R _ K
    exact RelationalTail.pos J (T _ _ U V E)

theorem separator {rev : Bool} {f : Value → Value} {U V : Family} {a b ca cb : Value}
    (A : le ca cb) (O : le a b) (H : Controlled f ca cb) (HU : Center a b U) (HV : Center a b V)
    (B : ∀ x, InWindow x a b → InWindow x ca cb)
    (E : ∃ w, Upper U w ∧ Lower V w) (R : MapRate rev f a b) :
    Separated rev (name ca cb f U) (name ca cb f V) := by
  have UL := NamedQuotient.supply O HU f
  have VL := NamedQuotient.supply O HV f
  have UB := NamedQuotient.supply A (widenCenter O HU B) f
  have VB := NamedQuotient.supply A (widenCenter O HV B) f
  have AU := mapRestriction O H HU B
  have AV := mapRestriction O H HV B
  have F := restrictControl H B
  cases rev
  · obtain ⟨w,U,V⟩ := ControlledMapOrder0305.forward O F HU HV E R
    exact ⟨w,(FixedSorted.both UL UB AU w).2.mp U,(FixedSorted.both VL VB AV w).1.mp V⟩
  · obtain ⟨w,V,U⟩ := ControlledMapOrder0305.backward O F HU HV E R
    exact ⟨w,(FixedSorted.both VL VB AV w).2.mp V,(FixedSorted.both UL UB AU w).1.mp U⟩

/-- Branch substitution with one agreed broad coordinate graph. The
    only order input is the source separation certificate and a rational
    signed rate on the branch. All image endpoint receipts are derived. -/
theorem branch (p q : Row) (l k : Nat)
    {rev : Bool} {f : Value → Value} {ca cb a b c d : Value} {G : Value → Graph}
    {X U V : Family} {s P N : Int}
    (A : le ca cb) (O : le a b) (O' : le c d)
    (HX : Center ca cb X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k c d (name ca cb f X) s P N)
    (B : ∀ x, InWindow x a b → InWindow x ca cb)
    (B' : ∀ x, InWindow x ca cb → InWindow (f x) c d)
    (H : Controlled f ca cb) (E : ∃ w, Upper U w ∧ Lower V w) (R : MapRate rev f a b)
    (D : ∀ x, Dense (G x) a b)
    (T : BlockPush rev f ca cb a b c d G (ValueJetMeshComparison0245.actualGraph p q l k)) :
    Supply (readings G ca cb a b X U V) ∧ Cauchy (readings G ca cb a b X U V) ∧
      Agree (readings G ca cb a b X U V)
        (integral p q l k c d (name ca cb f X) (name ca cb f U) (name ca cb f V)) := by
  have U' := CompletedControlledMap0305.mapCenter A H (widenCenter O HU B) B'
  have V' := CompletedControlledMap0305.mapCenter A H (widenCenter O HV B) B'
  have M := ControlledDecreasingSubstitution0315.approxMap H HX.1
  have MU := approxRestriction (ControlledDecreasingSubstitution0315.approxMap H HU.1) B
  have MV := approxRestriction (ControlledDecreasingSubstitution0315.approxMap H HV.1) B
  exact ⟨CompletedMeshSeam0320.supply G A O HX HU HV D E,
    BranchSubstitution0320.quotient p q l k O' C U' V' (separator A O H HU HV B E R)
      B' (fun x X => B' x (B x X)) (ordered R) M MU MV T⟩

/-- Increasing companion of ControlledDecreasingSubstitution0315,
    with no separately furnished image orientation or sample maps. -/
theorem increasing (p q : Row) (l k : Nat)
    {f : Value → Value} {a b c d : Value} {G : Value → Graph}
    {X U V : Family} {s P N : Int}
    (O : le a b) (O' : le c d) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k c d (name a b f X) s P N)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d)
    (H : Controlled f a b) (E : ∃ w, Upper U w ∧ Lower V w) (R : Rate f a b)
    (D : ∀ x, Dense (G x) a b)
    (T : NonlinearJointCompletion0305.BlockPush f a b c d G (ValueJetMeshComparison0245.actualGraph p q l k)) :
    Supply (ParametricMesh0230.jointRead G a b X U V) ∧ Cauchy (ParametricMesh0230.jointRead G a b X U V) ∧
      Agree (ParametricMesh0230.jointRead G a b X U V)
        (integral p q l k c d (name a b f X) (name a b f U) (name a b f V)) :=
  branch (rev:=false) p q l k O O O' HX HU HV C (fun _ X => X) B H E R D T

#print axioms restrictControl
#print axioms mapRestriction
#print axioms separator
#print axioms branch
#print axioms increasing
end CoefficientPole.ControlledBranchSubstitution0325
