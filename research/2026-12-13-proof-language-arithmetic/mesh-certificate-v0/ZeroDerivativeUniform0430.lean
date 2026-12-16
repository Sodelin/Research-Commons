import GenericUniformFTC0430
set_option autoImplicit false
namespace CoefficientPole.ZeroDerivativeUniform0430
open CutHost (Point rat less)
open ModulusZone (Value)
open NamedGraph (Agree constant)
open RelationalTail (Family Late Sep)
open RealTagTree0420 (Graph Tree)
open RealGrid (guess)
open GenericUniformFTC0430 (UniformDerivative)
open ExpUniform0420 (HeightWindow)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open PrimitiveIncrement (difference)

def zeroGraph : Graph := fun _ V => V = rat (atom 0)

theorem zeroSample {m : Int} {X Y : Point} {S : Family}
    (T : Tree zeroGraph m X Y S) (n : Nat) :
    ∃ v, Late S n v ∧ v.v = 0 := by
  induction T with
  | @leaf X Y T V _ _ _ H =>
    change V = rat (atom 0) at H
    subst V
    obtain ⟨x,X0⟩ := RealGrid.supply X n
    obtain ⟨y,Y0⟩ := RealGrid.supply Y n
    refine ⟨_,⟨n,Nat.le_refl _,x,y,atom 0,X0,Y0,RealGrid.fixed (atom 0) n,rfl⟩,?_⟩
    simp only [WindowSlope.area,atom,Int.mul_zero]
  | join _ _ IH JH =>
    obtain ⟨x,X,X0⟩ := IH
    obtain ⟨y,Y,Y0⟩ := JH
    exact ⟨_,PiecewiseMesh.assemble X Y,by simp only [add,AdjacentSplice.plus,X0,Y0,Int.zero_mul,Int.zero_add]⟩

theorem zeroScore {m : Int} {X Y : Point} {S : Family} (T : Tree zeroGraph m X Y S) :
    Agree S (constant (atom 0)) := by
  apply CofinalSameAgreement0215.agree (RealTagTree0420.complete T).2 AnchoredRateCongruence0410.zeroReady.2
  intro n
  obtain ⟨v,V,Z⟩ := zeroSample T n
  exact ⟨v,atom 0,V,⟨n,Nat.le_refl _,rfl⟩,by simp only [Same,atom,Z,Int.zero_mul]⟩

private theorem posGap (k : Int) (x y : Value) :
    Sep k (atom 0) (add y (neg x)) ↔ Sep k x y := by
  simp only [RelationalTail.Sep,atom,add,AdjacentSplice.plus,neg,Int.one_mul,Int.mul_one,
    Int.zero_mul,Int.sub_zero,Int.neg_zero,Int.add_zero,Int.neg_mul,Int.sub_eq_add_neg,Int.mul_comm y.d x.d]

private theorem negGap (k : Int) (x y : Value) :
    Sep k (add y (neg x)) (atom 0) ↔ Sep k y x := by
  simp only [RelationalTail.Sep,atom,add,AdjacentSplice.plus,neg,Int.one_mul,Int.mul_one,
    Int.zero_mul,Int.zero_sub,Int.add_zero,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_add,
    Int.neg_neg,Int.mul_comm y.d x.d,Int.add_comm]

/-- Cancellation compares the original independent operand readings, not
    the equality or exact choice of any pair of numerical approximants. -/
theorem cancel {F G : Family} (H : Agree (difference G F) (constant (atom 0))) :
    Agree F G := by
  constructor
  · intro j J
    obtain ⟨n,N⟩ := H.2 j J
    exact ⟨n,fun x y X Y E => N (atom 0) (add y (neg x)) ⟨n,Nat.le_refl _,rfl⟩
      (PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩) ((negGap j x y).mpr E)⟩
  · intro j J
    obtain ⟨n,N⟩ := H.1 j J
    exact ⟨n,fun y x Y X E => N (add y (neg x)) (atom 0) (PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩)
      ⟨n,Nat.le_refl _,rfl⟩ ((posGap j x y).mpr E)⟩

theorem incrementZero {P : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative zeroGraph P l u) (HX : HeightWindow l u X)
    (HY : HeightWindow l u Y) (XY : less X Y) :
    Agree (RealMeshReverse0420.increment P X Y) (constant (atom 0)) := by
  have C (j : Int) (J : 0<j) : MetricChart.Close j (RealMeshReverse0420.increment P X Y) (constant (atom 0)) := by
    have J2 : 0<2*j := Int.mul_pos (by decide) J
    obtain ⟨m,M,H⟩ := GenericUniformFTC0430.uniform D J2
    obtain ⟨S,T⟩ := CompletedMeshSupply0425.openSupply (G:=zeroGraph) M XY (fun _ _ _ => ⟨_,rfl⟩)
    exact NamedContinuity.join (RealTagTree0420.complete T).1
      (NamedContinuity.reverse (H X Y S HX HY T)) (NamedContinuity.close_of_agree (zeroScore T) J2)
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := C j J
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun y x Y X => (N x y X Y).1⟩

theorem asc {P : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative zeroGraph P l u) (HX : HeightWindow l u X)
    (HY : HeightWindow l u Y) (XY : less X Y) :
    CutHost.Same (P X) (P Y) := by
  have E := cancel (incrementZero D HX HY XY)
  apply CutHost.tight
  · rintro ⟨p,U,L⟩
    exact RelationalTail.disjoint (RealGrid.supply (P X))
      (RelationalTail.lower_transfer (RealGrid.supply (P Y)) E.2 (RealGrid.lower L)) (RealGrid.upper U)
  · rintro ⟨p,U,L⟩
    exact RelationalTail.disjoint (RealGrid.supply (P Y))
      (RelationalTail.lower_transfer (RealGrid.supply (P X)) E.1 (RealGrid.lower L)) (RealGrid.upper U)

private theorem noStrict {X Y : Point} (E : CutHost.Same X Y) : ¬less X Y := by
  rintro ⟨p,U,L⟩
  exact X.core.apart p ((E p).1.mpr L) U

/-- A zero derivative with a uniform interval modulus forces constancy on
    the entire closed interval. No orientation/trichotomy assumption is
    needed at the two independently named input points. -/
theorem constancy {P : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative zeroGraph P l u) (HX : HeightWindow l u X)
    (HY : HeightWindow l u Y) : CutHost.Same (P X) (P Y) := by
  have reverse {A B : Point} (E : CutHost.Same A B) : CutHost.Same B A :=
    fun p => ⟨(E p).1.symm,(E p).2.symm⟩
  have contradiction {R : Prop} (H : ∀ E : CutHost.Same (P X) (P Y), ¬ R)
      (T : R) : False := by
    have XY : ¬less X Y := fun p => H (asc D HX HY p) T
    have YX : ¬less Y X := fun p => H (reverse (asc D HY HX p)) T
    have e : X = Y := CutHost.extensional X Y (CutHost.tight XY YX)
    exact H (by rw [e]; exact fun _ => ⟨Iff.rfl,Iff.rfl⟩) T
  exact CutHost.tight (contradiction noStrict) (contradiction (fun E => noStrict (reverse E)))

#print axioms zeroSample
#print axioms zeroScore
#print axioms cancel
#print axioms incrementZero
#print axioms asc
#print axioms constancy
end CoefficientPole.ZeroDerivativeUniform0430
