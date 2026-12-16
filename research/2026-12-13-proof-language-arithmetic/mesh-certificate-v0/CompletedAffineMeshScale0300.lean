import CofinalSameAgreement0215
import CofinalMeshAgreement0225
import CompletedHornerArithmetic0055
set_option autoImplicit false
namespace CoefficientPole.CompletedAffineMeshScale0300
open ModulusZone (Value)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (constant Agree)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open OrientedCut (reverse neg)
open SignedOrderCore (positive)
local notation "M" => RealLinear.mul

def scale (s : Value) (F : Family) : Family := RealLinear.product (constant s) F

theorem scaleLate {s : Value} {F : Family} {n : Nat} {v : Value} :
    Late (scale s F) n v ↔ ∃ x, Late F n x ∧ v=M s x := by
  constructor
  · intro H
    obtain ⟨i,I,t,T,⟨j,J,TS⟩,L,EQ⟩ := H
    change t=s at TS
    exact ⟨T,lower_cutoff I L,by rw [←TS]; exact EQ⟩
  · rintro ⟨x,X,rfl⟩
    exact (RealLinear.center (constant s) F).pack n s x ⟨n,Nat.le_refl _,rfl⟩ X

private theorem constReady (s : Value) : Supply (constant s) ∧ Cauchy (constant s) :=
  let Z := BernsteinLocalMargin2140.rationalCenter (a:=s) (b:=s) (x:=s)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  ⟨Z.1,Z.2.1⟩

theorem complete (s : Value) {F : Family} (S : Supply F) (C : Cauchy F) :
    Supply (scale s F) ∧ Cauchy (scale s F) :=
  let Z := constReady s
  ⟨RealLinear.supply (RealLinear.center _ _) Z.1 S,
    CompletedHornerArithmetic0055.productCauchy Z.1 S Z.2 C⟩

/-- Actual affine mesh witnesses can use different degrees or rational
    representations on the two sides. One matched pair per cutoff is
    enough after both named completions have been established. -/
theorem fromCofinal (s : Value) {F G : Family} (SF : Supply F) (CF : Cauchy F) (CG : Cauchy G)
    (W : ∀ n, ∃ x y, Late F n x ∧ Late G n y ∧ Same (M s x) y) :
    Agree (scale s F) G := by
  apply CofinalSameAgreement0215.agree (complete s SF CF).2 CG
  intro n
  obtain ⟨x,y,X,Y,E⟩ := W n
  exact ⟨M s x,y,scaleLate.mpr ⟨x,X,rfl⟩,Y,E⟩

/-- Alternatively one-way transport of every sufficiently late reading
    proves Cauchy of the scaled name, even without separate regularity
    of the unscaled source. -/
theorem fromAllLate (s : Value) {F G : Family} (SG : Supply G) (CG : Cauchy G)
    (W : ∃ i, ∀ n, i≤n → ∀ x, Late F n x → ∃ y, Late G n y ∧ Same (M s x) y) :
    Cauchy (scale s F) ∧ Agree (scale s F) G := by
  obtain ⟨i,I⟩ := W
  have P : CofinalMeshAgreement0225.Tracks (scale s F) G := by
    intro j J
    refine ⟨i,fun n N u U => ?_⟩
    obtain ⟨x,X,rfl⟩ := scaleLate.mp U
    obtain ⟨y,Y,E⟩ := I n N x X
    exact ⟨y,Y,CanonicalSecant.same_near J E⟩
  exact ⟨CofinalMeshAgreement0225.cauchy SG CG P,CofinalMeshAgreement0225.agree CG P⟩

theorem scaleNegValue (s x : Value) : M (neg s) x = neg (M s x) := by
  have ext {u v : Value} (A : u.v=v.v) (B : u.d=v.d) : u=v := by
    cases u; cases v; cases A; cases B; rfl
  exact ext (Int.neg_mul _ _) rfl

theorem negValueScale (s x : Value) : M s (neg x) = neg (M s x) := by
  have ext {u v : Value} (A : u.v=v.v) (B : u.d=v.d) : u=v := by
    cases u; cases v; cases A; cases B; rfl
  exact ext (Int.mul_neg _ _) rfl

theorem reverseLate (s : Value) {F : Family} {n : Nat} {v : Value} :
    Late (scale s (reverse F)) n v ↔ Late (reverse (scale s F)) n v := by
  constructor
  · rintro H
    obtain ⟨_,X,rfl⟩ := scaleLate.mp H
    obtain ⟨u,U,rfl⟩ := OrientedCut.late.mp X
    rw [negValueScale]
    exact OrientedCut.late.mpr ⟨_,scaleLate.mpr ⟨u,U,rfl⟩,rfl⟩
  · rintro H
    obtain ⟨_,X,rfl⟩ := OrientedCut.late.mp H
    obtain ⟨u,U,rfl⟩ := scaleLate.mp X
    rw [←negValueScale]
    exact scaleLate.mpr ⟨_,OrientedCut.late.mpr ⟨u,U,rfl⟩,rfl⟩

/-- Reversing the oriented mesh changes the sign of the multiplier.
    Negative affine coordinate maps need no extra positivity premise. -/
theorem fromReverse (s : Value) {F G : Family} (SF : Supply F) (CF : Cauchy F) (CG : Cauchy G)
    (W : ∀ n, ∃ x y, Late F n x ∧ Late G n y ∧ Same (M s x) (neg y)) :
    Agree (scale (neg s) F) G := by
  apply fromCofinal _ SF CF CG
  intro n
  obtain ⟨x,y,X,Y,E⟩ := W n
  refine ⟨x,y,X,Y,?_⟩
  rw [scaleNegValue,←OrientedCut.involution y]
  change Same (neg (M s x)) (neg (neg y))
  simpa only [Same,neg,Int.neg_mul] using congrArg (fun a : Int => -a) E

/-- A collapsed (zero-slope) map sends every supplied source name to
    the zero increment, independent of the ordinates of that source. -/
theorem collapse {s : Value} (Z : s.v=0) {F : Family} (SF : Supply F) :
    Supply (scale s F) ∧ Cauchy (scale s F) ∧ Agree (scale s F) (constant (atom 0)) := by
  have SZ := constReady (atom 0)
  have E (w : Value) : Same (M s w) (atom 0) := by simp [Same,RealLinear.mul,atom,Z]
  refine ⟨RealLinear.supply (RealLinear.center _ _) (constReady s).1 SF,fromAllLate s SZ.1 SZ.2 ?_⟩
  exact ⟨0,fun n _ w _ => ⟨atom 0,⟨n,Nat.le_refl _,rfl⟩,E w⟩⟩

#print axioms fromCofinal
#print axioms fromAllLate
#print axioms reverseLate
#print axioms fromReverse
#print axioms collapse
end CoefficientPole.CompletedAffineMeshScale0300
