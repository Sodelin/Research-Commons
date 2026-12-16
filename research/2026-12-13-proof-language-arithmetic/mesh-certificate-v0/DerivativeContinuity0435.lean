import ProductRule0430
set_option autoImplicit false
namespace CoefficientPole.DerivativeContinuity0435
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open NamedGraph (Agree constant)
open CalibrationCharacterization (Ready)
open AdjacentSplice (Same same_trans)
open AnchoredMean (Up)
open MetricChart (Close)
open MovingWindow (Near atom)
open EndpointMotion (add)
open OrientedCut (neg)
open SymbolicResidual0015 (disp)
open PrimitiveIncrement (difference)
open ProductRule0430 (Local)
local notation "P" => RealLinear.product
local notation "R" => SignedQuotient.rate
local notation "M" => RealLinear.mul
local notation "Z" => constant (atom 0)

private theorem differenceReady {A B : Family} (RA : Ready A) (RB : Ready B) :
    Ready (difference A B) :=
  ⟨PrimitiveIncrement.supply RA.1 RB.1,PrimitiveIncrement.below RA.2 RB.2⟩

private theorem zeroReady : Ready Z := by
  constructor
  · intro n
    exact ⟨atom 0,n,Nat.le_refl _,rfl⟩
  · intro j J
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ H
    exact Int.lt_irrefl _ (RelationalTail.pos J H)

theorem differenceNear (x y : Value) (j : Int) :
    Near j x y ↔ Near j (add y (neg x)) (atom 0) := by
  have A : RelationalTail.Sep j x y ↔ RelationalTail.Sep j (atom 0) (add y (neg x)) := by
    simp only [RelationalTail.Sep,add,AdjacentSplice.plus,neg,atom,
      Int.one_mul,Int.mul_one,Int.neg_mul,Int.mul_neg,Int.zero_mul,Int.mul_zero,Int.sub_zero,
      ←Int.sub_eq_add_neg,Int.mul_comm]
  have B : RelationalTail.Sep j y x ↔ RelationalTail.Sep j (add y (neg x)) (atom 0) := by
    simp only [RelationalTail.Sep,add,AdjacentSplice.plus,neg,atom,
      Int.one_mul,Int.mul_one,Int.neg_mul,Int.zero_mul,Int.zero_sub,
      ←Int.sub_eq_add_neg,Int.neg_sub]
  exact ⟨fun H => ⟨fun S => H.2 (B.mpr S),fun S => H.1 (A.mpr S)⟩,
    fun H => ⟨fun S => H.2 (A.mp S),fun S => H.1 (B.mp S)⟩⟩

theorem differenceClose {A B : Family} {j : Int} :
    Close j A B ↔ Close j (difference B A) Z := by
  constructor
  · rintro ⟨n,N⟩
    refine ⟨n,?_⟩
    rintro _ _ U ⟨_,_,rfl⟩
    obtain ⟨y,x,Y,X,rfl⟩ := PrimitiveIncrement.late.mp U
    exact (differenceNear x y j).mp (N x y X Y)
  · rintro ⟨n,N⟩
    exact ⟨n,fun x y X Y => (differenceNear x y j).mpr
      (N _ _ (PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩) ⟨n,Nat.le_refl _,rfl⟩)⟩

private theorem separated {X Y : Family} (H : Up X Y ∨ Up Y X) :
    ∃ i : Nat, ∀ x y, Late X i x → Late Y i y → ¬Same x y := by
  rcases H with ⟨j,J,i,I⟩|⟨j,J,i,I⟩
  · exact ⟨i,fun x y NX NY E => Int.ne_of_lt (RelationalTail.pos J (I x y NX NY)) E⟩
  · exact ⟨i,fun x y NX NY E => Int.ne_of_lt (RelationalTail.pos J (I y x NY NX)) E.symm⟩

/-- Multiplying a genuine signed secant by its actual completed
    displacement recovers the signed change of ordinate exactly. -/
theorem increment {X Y A B : Family} (RX : Ready X) (RY : Ready Y)
    (RA : Ready A) (RB : Ready B) (H : Up X Y ∨ Up Y X) :
    Agree (difference B A) (P (difference Y X) (R X A Y B)) := by
  have S := ProductSecant0430.readyRate RX RA RY RB H
  have W := differenceReady RY RX
  have V := differenceReady RB RA
  have C := CompletedHornerArithmetic0055.productCauchy W.1 S.1 W.2 S.2
  apply CofinalSameAgreement0215.agree V.2 C
  intro n
  obtain ⟨i,I⟩ := separated H
  obtain ⟨x,NX⟩ := RX.1 (max i n)
  obtain ⟨y,NY⟩ := RY.1 (max i n)
  obtain ⟨a,NA⟩ := RA.1 n
  obtain ⟨b,NB⟩ := RB.1 n
  have Q := I x y (lower_cutoff (Nat.le_max_left ..) NX) (lower_cutoff (Nat.le_max_left ..) NY)
  have U := lower_cutoff (Nat.le_max_right ..) NX
  have V0 := lower_cutoff (Nat.le_max_right ..) NY
  have D := PrimitiveIncrement.late.mpr ⟨y,x,V0,U,rfl⟩
  let r := ProductSecant0430.divided x y a b
  have E := ProductSecant0430.area_exact x y a b Q
  have F : Late (R X A Y B) n r := SignedQuotient.late.mpr ⟨x,a,y,b,U,NA,V0,NB,Q,E⟩
  have G : Same (WindowSlope.area x y r) (M (disp x y) r) := by
    rw [TernarySecantControl0215.areaEq]
    exact rfl
  exact ⟨add b (neg a),M (disp x y) r,PrimitiveIncrement.late.mpr ⟨b,a,NB,NA,rfl⟩,
    (RealLinear.center (difference Y X) (R X A Y B)).pack n _ _ D F,same_trans E.symm G⟩

/-- A bounded limiting secant implies ordinate continuity along the
    actual punctured domain. The input radius is uniform; the inverse
    width may be arbitrarily large at different probing points. -/
theorem localContinuity {dom : Family → Prop} {X A D : Family} {B : Family → Family}
    (RX : Ready X) (RA : Ready A) (RD : Ready D)
    (RDom : ∀ Y, dom Y → Ready Y ∧ Ready (B Y) ∧ (Up X Y ∨ Up Y X))
    (H : Local dom X (fun Y => R X A Y (B Y)) (fun _ => D)) :
    Local dom X B (fun _ => A) := by
  intro j J
  have J2 := Int.mul_pos (by decide : (0:Int)<2) J
  have J4 := Int.mul_pos (by decide : (0:Int)<2) J2
  obtain ⟨k,K,T⟩ := ProductRule0430.productClose zeroReady RD J4
  obtain ⟨d,D0,M0⟩ := H k K
  let m := max d k
  refine ⟨m,Int.lt_of_lt_of_le D0 (Int.le_max_left ..),fun Y YD N => ?_⟩
  obtain ⟨RY,RB,XY⟩ := RDom Y YD
  have SW := differenceReady RY RX
  have SR := ProductSecant0430.readyRate RX RA RY RB XY
  have S := RealLinear.supply (RealLinear.center _ _) SW.1 SR.1
  have Q := T _ _ (differenceClose.mp (NamedContinuity.clip K (Int.le_max_right ..) N))
    (M0 Y YD (NamedContinuity.clip D0 (Int.le_max_left ..) N))
  obtain ⟨U,_,A0⟩ := CompletedAffineMeshScale0300.collapse (s:=atom 0) rfl RD.1
  have V := NamedContinuity.join U Q (NamedContinuity.close_of_agree A0 J4)
  have W := NamedContinuity.join S (NamedContinuity.close_of_agree (increment RX RY RA RB XY) J2) V
  exact NamedContinuity.reverse (differenceClose.mpr W)

/-- The usual product-rule hypotheses suffice on the apart domain:
    the earlier continuity premise is derived from the factor secants. -/
theorem product {dom : Family → Prop} {X A C DF DG : Family} {B D : Family → Family}
    (RX : Ready X) (RA : Ready A) (RC : Ready C) (RF : Ready DF) (RG : Ready DG)
    (RDom : ∀ Y, dom Y → Ready Y ∧ Ready (B Y) ∧ Ready (D Y) ∧ (Up X Y ∨ Up Y X))
    (FD : Local dom X (fun Y => R X A Y (B Y)) (fun _ => DF))
    (GD : Local dom X (fun Y => R X C Y (D Y)) (fun _ => DG)) :
    Local dom X (fun Y => R X (P A C) Y (P (B Y) (D Y)))
      (fun _ => PiecewiseMesh.pair (P DF C) (P A DG)) := by
  apply ProductRule0430.limit RX RA RC RF RG RDom FD GD
  exact localContinuity RX RC RG (fun Y YD => let ⟨A,_,B,E⟩ := RDom Y YD; ⟨A,B,E⟩) GD

#print axioms differenceClose
#print axioms increment
#print axioms localContinuity
#print axioms product
end CoefficientPole.DerivativeContinuity0435

