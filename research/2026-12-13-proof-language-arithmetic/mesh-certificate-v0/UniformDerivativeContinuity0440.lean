import BoundedSecantLipschitz0435
import IntegratingFactor0435
set_option autoImplicit false
namespace CoefficientPole.UniformDerivativeContinuity0440
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff Sep)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open NamedGraph (Agree)
open FiniteIntervalBounds (Bounded)
open MovingWindow (Near atom)
open CutHost (Point less)
open RealGrid (guess)
open RealTagTree0420 (Graph)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative secant)
open BoundedSecantLipschitz0435 (TailBound)
open SignedOrderCore (weak)

private theorem enlarge {x y : Value} {M : Int} (B : Bounded M y) (H : Near 1 x y) :
    Bounded (M+1) x := by
  obtain ⟨L,U⟩ := B
  change (-M)*y.d≤y.v*1 at L
  change y.v*1≤M*y.d at U
  rw [Int.mul_one] at L U
  have A := Int.lt_of_not_ge H.1
  have C := Int.lt_of_not_ge H.2
  change 1*(y.v*x.d-x.v*y.d)<x.d*y.d at A
  change 1*(x.v*y.d-y.v*x.d)<y.d*x.d at C
  simp only [Int.one_mul,Int.mul_comm y.d x.d] at A C
  have E := Int.mul_le_mul_of_nonneg_right L (weak x.pos)
  have F := Int.mul_le_mul_of_nonneg_right U (weak x.pos)
  have EN : -(M*(x.d*y.d))≤y.v*x.d := by
    rw [←Int.neg_mul,Int.mul_comm x.d y.d,←Int.mul_assoc]
    exact E
  have FN : y.v*x.d≤M*(x.d*y.d) := by
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using F
  constructor
  · change (-(M+1))*x.d ≤ x.v*1
    rw [Int.mul_one]
    apply Int.le_of_mul_le_mul_right _ y.pos
    rw [Int.mul_assoc,Int.neg_mul,Int.add_mul,Int.one_mul,Int.neg_add]
    omega
  · change x.v*1 ≤ (M+1)*x.d
    rw [Int.mul_one]
    apply Int.le_of_mul_le_mul_right _ y.pos
    simp only [Int.add_mul,Int.one_mul,Int.mul_assoc]
    omega

theorem boundTransfer {F G : Family} {M : Int} (RF : Ready F) (B : TailBound M F)
    (C : Close 1 F G) : TailBound (M+1) G := by
  obtain ⟨i,I⟩ := B
  obtain ⟨n,N⟩ := C
  let t := max i n
  obtain ⟨x,X⟩ := RF.1 t
  refine ⟨t,fun y Y => ?_⟩
  have E := N x y (lower_cutoff (Nat.le_max_right ..) X) (lower_cutoff (Nat.le_max_right ..) Y)
  exact enlarge (I x (lower_cutoff (Nat.le_max_left ..) X)) ⟨E.2,E.1⟩

private theorem stableGap {F G : Family} (RF : Ready F) (RG : Ready G)
    {j : Int} (J : 0<j) :
    ∃ n : Nat, (∀ x y, Late F n x → Late G n y → Sep j x y → ¬Close (2*(2*j)) F G) := by
  have J2 := Int.mul_pos (by decide : (0:Int)<2) J
  have J4 := Int.mul_pos (by decide : (0:Int)<2) J2
  obtain ⟨i,I⟩ := RF.2 (2*j) J2
  obtain ⟨r,R⟩ := RG.2 (2*(2*j)) J4
  let n := max i r
  refine ⟨n,fun x y X Y S C => ?_⟩
  obtain ⟨d,D⟩ := C
  let k := max n d
  obtain ⟨u,U⟩ := RF.1 k
  obtain ⟨v,V⟩ := RG.1 k
  have A := I u x (lower_cutoff (Nat.le_max_left ..) (lower_cutoff (Nat.le_max_left ..) U))
    (lower_cutoff (Nat.le_max_left ..) X)
  have B := R y v (lower_cutoff (Nat.le_max_right ..) Y)
    (lower_cutoff (Nat.le_max_right ..) (lower_cutoff (Nat.le_max_left ..) V))
  have T := (RelationalTail.split S u).resolve_left A
  exact (D u v (lower_cutoff (Nat.le_max_right ..) U) (lower_cutoff (Nat.le_max_right ..) V)).1
    ((RelationalTail.split T v).resolve_right B)

/-- Classical trichotomy is unnecessary. A bad rational output pair
    gives stable separation, against either the apart estimate or the
    extensional equal-input case. -/
theorem bySides {F G : Family} (RF : Ready F) (RG : Ready G) {J : Int} (P : 0<J)
    {S : Prop} (A : S → Close (2*(2*J)) F G) (B : ¬S → Agree F G) : Close J F G := by
  obtain ⟨i,I⟩ := stableGap RF RG P
  obtain ⟨r,R⟩ := stableGap RG RF P
  have J4 := Int.mul_pos (by decide : (0:Int)<2) (Int.mul_pos (by decide : (0:Int)<2) P)
  refine ⟨max i r,fun x y X Y => ?_⟩
  constructor
  · intro H
    have Z := I x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y) H
    exact Z (NamedContinuity.close_of_agree (B (fun S => Z (A S))) J4)
  · intro H
    have Z := R y x (lower_cutoff (Nat.le_max_right ..) Y) (lower_cutoff (Nat.le_max_right ..) X) H
    have E := B (fun S => Z (NamedContinuity.reverse (A S)))
    exact Z (NamedContinuity.reverse (NamedContinuity.close_of_agree E J4))

private theorem equalUnlessOrdered {X Y : Point} (E : ¬(less X Y ∨ less Y X)) : X=Y := by
  apply IntegratingFactor0435.eqOfAgree
  apply LaurentRootGuardRecalibration0125.agreeOfNotApart (RealGrid.ready X).2 (RealGrid.ready Y).2
  rintro ⟨r,⟨U,L⟩|⟨L,U⟩⟩
  · exact E (.inl ⟨r,(RealGrid.tests X r).2.mp U,(RealGrid.tests Y r).1.mp L⟩)
  · exact E (.inr ⟨r,(RealGrid.tests Y r).2.mp U,(RealGrid.tests X r).1.mp L⟩)

def RangeBound (G : Graph) (l u : Value) (M : Int) : Prop :=
  ∀ T V : Point, HeightWindow l u T → G T V → TailBound M (guess V)

def TotalOn (G : Graph) (l u : Value) : Prop :=
  ∀ T : Point, HeightWindow l u T → ∃ V, G T V

theorem uniform {G : Graph} {F : Point → Point} {l u : Value}
    (D : UniformDerivative G F l u) (Q : TotalOn G l u) {M : Int}
    (M0 : 0≤M) (RB : RangeBound G l u M) {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ X Y, HeightWindow l u X → HeightWindow l u Y →
      Close r (guess X) (guess Y) → Close j (guess (F X)) (guess (F Y)) := by
  obtain ⟨m,MP,W⟩ := D 1 (by decide)
  let k := 2*(2*j)
  let t := (2*(2*k))*(M+1)
  have K : 0<k := Int.mul_pos (by decide) (Int.mul_pos (by decide) J)
  have T : 0<t := Int.mul_pos
    (Int.mul_pos (by decide) (Int.mul_pos (by decide) K)) (by omega)
  let r := max m t
  have pos {X Y : Point} (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
      (XY : less X Y) (N : Close r (guess X) (guess Y)) : Close k (guess (F X)) (guess (F Y)) := by
    have RX := RealGrid.ready X
    obtain ⟨V,V0⟩ := Q X HX
    have S := W X X Y V HX HX HY XY V0
      (NamedContinuity.close_of_agree ⟨RX.2,RX.2⟩ MP)
      (NamedContinuity.clip MP (Int.le_max_left ..) N)
    exact BoundedSecantLipschitz0435.close RX (RealGrid.ready Y) (RealGrid.ready (F X))
      (RealGrid.ready (F Y)) (.inl (WindowRate.wide XY)) K
      (boundTransfer (RealGrid.ready V) (RB X V HX V0) S)
      (NamedContinuity.clip T (Int.le_max_right ..) N)
  refine ⟨r,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun X Y HX HY N => ?_⟩
  apply bySides (RealGrid.ready (F X)) (RealGrid.ready (F Y)) J (S:=less X Y ∨ less Y X)
  · intro H
    exact H.elim (fun XY => pos HX HY XY N)
      (fun YX => NamedContinuity.reverse (pos HY HX YX (NamedContinuity.reverse N)))
  · intro H
    rw [equalUnlessOrdered H]
    exact ⟨(RealGrid.ready (F Y)).2,(RealGrid.ready (F Y)).2⟩

def selfGraph (F : Point → Point) : Graph := fun T V => V=F T

theorem self {F : Point → Point} {l u a b : Value}
    (D : UniformDerivative (selfGraph F) F l u)
    (B : ∀ T, HeightWindow l u T → ClosureTag.Inside a b (F T)) {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ X Y, HeightWindow l u X → HeightWindow l u Y →
      Close r (guess X) (guess Y) → Close j (guess (F X)) (guess (F Y)) := by
  obtain ⟨M,MP,U⟩ := WeightedReal0420.namedBox a b
  apply uniform D (fun T _ => ⟨F T,rfl⟩) (weak MP) (M:=M)
  · intro T V H E
    change V=F T at E
    subst V
    obtain ⟨n,N,_⟩ := U (F T) (F T) (B T H) (B T H)
    exact ⟨n,N⟩
  · exact J

#print axioms bySides
#print axioms uniform
#print axioms self
end CoefficientPole.UniformDerivativeContinuity0440

