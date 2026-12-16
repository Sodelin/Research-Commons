import ODEWithoutStock0445
set_option autoImplicit false
namespace CoefficientPole.ScalarODEStock0450
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open NamedGraph (Agree constant)
open MovingWindow (atom Near)
open SignedOrderCore (weak)
open CutHost (Point less)
open RealGrid (guess)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative secant)
open BoundedSecantLipschitz0435 (TailBound)
open UniformDerivativeContinuity0440 (selfGraph boundTransfer)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open AnchoredMean (Up)
open AdjacentSplice (Same)
local notation "PR" => RealLinear.product
local notation "SR" => SignedQuotient.rate

private theorem tailProduct {A B : Family} {M N : Int} (MP : 0≤M) (NP : 0≤N)
    (A0 : TailBound M A) (B0 : TailBound N B) : TailBound (M*N) (PR A B) := by
  obtain ⟨i,I⟩ := A0
  obtain ⟨j,J⟩ := B0
  refine ⟨max i j,fun w W => ?_⟩
  obtain ⟨x,y,X,Y,E⟩ := (RealLinear.center A B).unpack _ _ W
  have Q := bounded_mul MP NP (I x (lower_cutoff (Nat.le_max_left ..) X))
    (J y (lower_cutoff (Nat.le_max_right ..) Y))
  exact ⟨GaugeReplay.carryLe rfl E.symm Q.1,GaugeReplay.carryLe E.symm rfl Q.2⟩

private theorem tailPair {A B : Family} {M N : Int}
    (A0 : TailBound M A) (B0 : TailBound N B) : TailBound (M+N) (PiecewiseMesh.pair A B) := by
  obtain ⟨i,I⟩ := A0
  obtain ⟨j,J⟩ := B0
  refine ⟨max i j,?_⟩
  rintro _ ⟨d,D,x,y,X,Y,rfl⟩
  exact bounded_add (I x (lower_cutoff (Nat.le_trans (Nat.le_max_left ..) D) X))
    (J y (lower_cutoff (Nat.le_trans (Nat.le_max_right ..) D) Y))

private theorem recombine {A B : Family} (RA : Ready A) (RB : Ready B) :
    Agree (PiecewiseMesh.pair A (difference B A)) B := by
  apply CofinalSameAgreement0215.agree (PiecewiseMesh.close RA.2 (PrimitiveIncrement.below RB.2 RA.2)) RB.2
  intro n
  obtain ⟨x,X⟩ := RA.1 n
  obtain ⟨y,Y⟩ := RB.1 n
  refine ⟨_,y,PiecewiseMesh.assemble X (PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩),Y,?_⟩
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem zero : Ready (constant (atom 0)) := by
  exact ⟨fun n => ⟨_,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,by
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ E
    exact Int.lt_irrefl _ (RelationalTail.pos J E)⟩⟩

theorem propagate {X Y A B : Family} (RX : Ready X) (RY : Ready Y) (RA : Ready A) (RB : Ready B)
    (H : Up X Y ∨ Up Y X) {V : Family} (RV : Ready V) {M N : Int} (NP : 0≤N)
    (B0 : TailBound M A) (V0 : TailBound N V) (C0 : Close 1 X Y) (D0 : Close 1 V (SR X A Y B)) :
    TailBound (M+N+3) B := by
  have D : TailBound (N+1) (SR X A Y B) := boundTransfer RV V0 D0
  have E : TailBound 1 (difference Y X) := boundTransfer zero
    (show TailBound 0 (constant (atom 0)) from ⟨0,by rintro _ ⟨_,_,rfl⟩; exact ⟨by decide,by decide⟩⟩)
    (NamedContinuity.reverse (DerivativeContinuity0435.differenceClose.mp C0))
  have PT : TailBound (1*(N+1)) (PR (difference Y X) (SR X A Y B)) :=
    tailProduct (by decide) (by omega) E D
  rw [Int.one_mul] at PT
  have RS := ProductSecant0430.readyRate RX RA RY RB H
  have WS : Ready (difference Y X) :=
    ⟨PrimitiveIncrement.supply RY.1 RX.1,PrimitiveIncrement.below RY.2 RX.2⟩
  have PS : Ready (PR (difference Y X) (SR X A Y B)) := IntegratingFactor0435.productReady WS RS
  have DS : Ready (difference B A) :=
    ⟨PrimitiveIncrement.supply RB.1 RA.1,PrimitiveIncrement.below RB.2 RA.2⟩
  have I := DerivativeContinuity0435.increment RX RY RA RB H
  have TD := boundTransfer PS PT (NamedContinuity.close_of_agree ⟨I.2,I.1⟩ (by decide))
  have TT := tailPair B0 TD
  have TS : Ready (PiecewiseMesh.pair A (difference B A)) :=
    ⟨PiecewiseMesh.supply.mpr ⟨RA.1,DS.1⟩,PiecewiseMesh.close RA.2 DS.2⟩
  have T := boundTransfer TS TT (NamedContinuity.close_of_agree (recombine RA RB) (by decide))
  rw [show M+(N+1+1)+1=M+N+3 by omega] at T
  exact T

open CutHost (rat)
open RealTagTree0420 (Graph Tree)
open RealGrid (Fine Tagged)
open CutAudit (lt)
open WindowSlope (le)
open UniformProductRule0440 (OnBound GraphBound)
open ProductPoint0405 (point)

def law (K : Point) (F : Point → Point) (T V : Point) : Prop :=
  V = point K (F T)

def next (C M : Int) := M+C*M+4

theorem derivativeStock {K A : Point} {C M : Int} (C0 : 0≤C) (M0 : 0≤M)
    (CK : TailBound C (guess K)) (AM : TailBound M (guess A)) :
    TailBound (C*M+1) (guess (point K A)) := by
  apply boundTransfer (ProductPoint0405.ready K A) (tailProduct C0 M0 CK AM)
  exact NamedContinuity.close_of_agree (ProductPoint0405.nameAgree K A) (by decide)

theorem lawBound {K : Point} {F : Point → Point} {l u : Value} {C M : Int}
    (C0 : 0≤C) (M0 : 0≤M) (CK : TailBound C (guess K)) (H : OnBound M F l u) :
    GraphBound (C*M+1) (law K F) l u := by
  intro T V W Z
  change V=point K (F T) at Z
  subst V
  exact derivativeStock C0 M0 CK (H T W)

theorem ordered {K : Point} {F : Point → Point} {l u : Value} {C : Int}
    (C0 : 0≤C) (CK : TailBound C (guess K))
    (D : UniformDerivative (law K F) F l u) :
    ∃ r : Int, 0<r ∧ ∀ X Y, HeightWindow l u X → HeightWindow l u Y → less X Y →
      Close r (guess X) (guess Y) → ∀ M : Int, 0≤M →
        TailBound M (guess (F X)) → TailBound (next C M) (guess (F Y)) := by
  obtain ⟨m,MP,W⟩ := D 1 (by decide)
  refine ⟨max m 1,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun X Y HX HY XY N M M0 E => ?_⟩
  let V := point K (F X)
  have RX := RealGrid.ready X
  have derivative := W X X Y V HX HX HY XY rfl
    (NamedContinuity.close_of_agree ⟨RX.2,RX.2⟩ MP)
    (NamedContinuity.clip MP (Int.le_max_left ..) N)
  have H := propagate RX (RealGrid.ready Y) (RealGrid.ready (F X)) (RealGrid.ready (F Y))
    (.inl (WindowRate.wide XY)) (RealGrid.ready V)
    (Int.add_nonneg (Int.mul_nonneg C0 M0) (by decide))
    E (derivativeStock C0 M0 CK E) (NamedContinuity.clip (by decide) (Int.le_max_right ..) N) derivative
  simpa only [next,Int.add_assoc] using H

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


private theorem widen {F : Family} {M N : Int} (MN : M≤N)
    (B : TailBound M F) : TailBound N F := by
  obtain ⟨i,I⟩ := B
  refine ⟨i,fun x X => ?_⟩
  obtain ⟨L,U⟩ := I x X
  have A := Int.mul_le_mul_of_nonneg_right MN (weak x.pos)
  constructor
  · change (-N)*x.d≤x.v*1
    change (-M)*x.d≤x.v*1 at L
    rw [Int.neg_mul] at L ⊢
    omega
  · change x.v*1≤N*x.d
    change x.v*1≤M*x.d at U
    exact Int.le_trans U A

/-- Branchless stock rule, proved by contradicting a bad finite sample.
    Neither the proposition S nor two arbitrary completed names need a
    decidable comparison. -/
private theorem boundBySides {S : Prop} {F : Family} (RF : Ready F) {M : Int}
    (A : S → TailBound M F) (B : ¬S → TailBound M F) : TailBound (M+1) F := by
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨RF.2,RF.2⟩) (by decide : (0:Int)<1)
  refine ⟨n,fun x X => ?_⟩
  by_cases Q : (-(M+1))*x.d≤x.v*1 ∧ x.v*1≤(M+1)*x.d
  · exact Q
  have E : ¬TailBound M F := by
    rintro ⟨i,I⟩
    obtain ⟨y,Y⟩ := RF.1 (max n i)
    have P := N x y X (lower_cutoff (Nat.le_max_left ..) Y)
    exact Q (enlarge (I y (lower_cutoff (Nat.le_max_right ..) Y)) P)
  exact False.elim (E (B (fun S => E (A S))))

def Between (A B T : Point) : Prop := ¬less T A ∧ ¬less B T

private theorem sameUnlessOrdered {X Y : Point} (E : ¬(less X Y ∨ less Y X)) : X=Y := by
  apply IntegratingFactor0435.eqOfAgree
  apply LaurentRootGuardRecalibration0125.agreeOfNotApart (RealGrid.ready X).2 (RealGrid.ready Y).2
  rintro ⟨r,⟨U,L⟩|⟨L,U⟩⟩
  · exact E (.inl ⟨r,(RealGrid.tests X r).2.mp U,(RealGrid.tests Y r).1.mp L⟩)
  · exact E (.inr ⟨r,(RealGrid.tests Y r).2.mp U,(RealGrid.tests X r).1.mp L⟩)

private theorem within {A B T : Point} {l u : Value} (HA : HeightWindow l u A)
    (HB : HeightWindow l u B) (H : Between A B T) : HeightWindow l u T :=
  ⟨fun E => (CutHost.cotrans E A).elim H.1 HA.1,fun E => (CutHost.cotrans E B).elim HB.2 H.2⟩

private theorem tagged {A B T : Point} (H : Between A B T) : Tagged A T B :=
  ⟨fun _ L => CutHost.left.mp ((CutHost.cotrans (CutHost.left.mpr L) T).resolve_right H.1),
    fun _ U => CutHost.right.mp ((CutHost.cotrans (CutHost.right.mpr U) T).resolve_left H.2)⟩

private theorem leftWindow (l u : Value) (H : lt l u) : HeightWindow l u (rat l) :=
  ⟨fun E => CutHost.asymm E E,fun E =>
    CutHost.asymm (CutHost.embed.mpr H) E⟩

private theorem rightWindow (l u : Value) (H : lt l u) : HeightWindow l u (rat u) :=
  ⟨fun E => CutHost.asymm (CutHost.embed.mpr H) E,fun E =>
    CutHost.asymm E E⟩

theorem seed {F : Family} (RF : Ready F) :
    ∃ M : Int, 0≤M ∧ TailBound M F := by
  obtain ⟨M,i,I⟩ := EscapingNoCompletion2335.cauchyBound RF.1 RF.2
  obtain ⟨x,X⟩ := RF.1 i
  have G : 0≤M := by
    apply Int.le_of_mul_le_mul_right _ x.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le x.v.natAbs) (I x X)
  refine ⟨M,G,i,fun x X => ?_⟩
  have H := I x X
  have L : x.v ≤ SquarefreeGuardTransfer.mag x.v := Int.le_natAbs
  have U : -x.v ≤ SquarefreeGuardTransfer.mag x.v := by
    simpa only [SquarefreeGuardTransfer.mag,Int.natAbs_neg] using (Int.le_natAbs (a:=-x.v))
  constructor
  · change (-M)*x.d≤x.v*1
    rw [Int.neg_mul,Int.mul_one]
    omega
  · change x.v*1≤M*x.d
    rw [Int.mul_one]
    exact Int.le_trans L H

/-- A single fixed fine tree controls the stock not just at its vertices,
    but at every point in its closed interval, including all seams. -/
theorem tree {F : Point → Point} {l u : Value} {r : Int} (RP : 0<r)
    (Next : Int → Int) (ex : ∀ M, 0≤M → M≤Next M)
    (Step : ∀ X Y, HeightWindow l u X → HeightWindow l u Y → less X Y →
      Close r (guess X) (guess Y) → ∀ M : Int, 0≤M →
        TailBound M (guess (F X)) → TailBound (Next M) (guess (F Y)))
    {G : Graph} {X Y : Point} {S : Family} (T : Tree G r X Y S)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    {M : Int} (M0 : 0≤M) (MX : TailBound M (guess (F X))) :
    ∃ N : Int, M≤N ∧ ∀ Z, Between X Y Z → TailBound N (guess (F Z)) := by
  induction T generalizing M with
  | @leaf A B T V AB Fineness T0 G0 =>
    refine ⟨Next M+1,by have H := ex M M0; omega,fun Z Z0 => ?_⟩
    have NZ := (RealFineClose0420.ends RP AB Fineness (tagged Z0)).1
    apply boundBySides (S:=less A Z) (RealGrid.ready (F Z))
    · intro AZ
      exact Step A Z HX (within HX HY Z0) AZ (NamedContinuity.reverse NZ) M M0 MX
    · intro AZ
      have E : A=Z := sameUnlessOrdered (fun H => H.elim AZ Z0.1)
      rw [←E]
      exact widen (ex M M0) MX
  | @join A B C S U L R IL IR =>
    have AB := RealTagTree0420.ordered L
    have BC := RealTagTree0420.ordered R
    have HB : HeightWindow l u B := within HX HY
      ⟨CutHost.asymm AB,CutHost.asymm BC⟩
    obtain ⟨N,MN,L0⟩ := IL HX HB M0 MX
    have MB := L0 B ⟨CutHost.asymm AB,fun H => CutHost.asymm H H⟩
    obtain ⟨P,NP,R0⟩ := IR HB HY (Int.le_trans M0 MN) MB
    refine ⟨P+1,by omega,fun Z H => ?_⟩
    apply boundBySides (S:=less B Z) (RealGrid.ready (F Z))
    · exact fun BZ => R0 Z ⟨CutHost.asymm BZ,H.2⟩
    · exact fun BZ => widen NP (L0 Z ⟨H.1,BZ⟩)

/-- The bound for the coefficient is constructed from one completed name.
    A single finite chart tree propagates the corresponding local growth
    ledger over the entire interval. Neither sign nor nonzero is needed. -/
theorem stock (K : Point) {F : Point → Point} {l u : Value}
    (D : UniformDerivative (law K F) F l u) (LU : lt l u) :
    ∃ M : Int, 0≤M ∧ OnBound M F l u := by
  obtain ⟨C,C0,CK⟩ := seed (RealGrid.ready K)
  obtain ⟨r,RP,Step⟩ := ordered C0 CK D
  obtain ⟨S,T⟩ := CompletedMeshSupply0425.supply (G:=law K F) RP (CutHost.embed.mpr LU)
    (fun T => ⟨point K (F T),rfl⟩)
  obtain ⟨M,M0,ML⟩ := seed (RealGrid.ready (F (rat l)))
  have EXT (M : Int) (M0 : 0≤M) : M≤next C M := by
    have H := Int.mul_nonneg C0 M0
    unfold next
    omega
  obtain ⟨N,MN,H⟩ := tree RP (next C) EXT Step T (leftWindow l u LU) (rightWindow l u LU) M0 ML
  exact ⟨N,Int.le_trans M0 MN,H⟩

theorem all (K : Point) {F : Point → Point} {l u : Value}
    (D : UniformDerivative (law K F) F l u) (O : le l u) :
    ∃ M : Int, 0<M ∧ OnBound M F l u := by
  by_cases E : l.v*u.d < u.v*l.d
  · obtain ⟨M,M0,B⟩ := stock K D E
    exact ⟨M+1,Int.add_pos_of_nonneg_of_pos M0 (by decide),
      ODEUniformUniqueness0440.boundMono (Int.le_add_of_nonneg_right (by decide)) B⟩
  · exact ODEWithoutStock0445.collapsed O E

theorem continuity (K : Point) {F : Point → Point} {l u : Value}
    (D : UniformDerivative (law K F) F l u) (O : le l u) :
    UniformProductRule0440.UniformContinuous F l u := by
  obtain ⟨C,C0,CK⟩ := seed (RealGrid.ready K)
  obtain ⟨M,MP,MF⟩ := all K D O
  have M0 := Int.le_of_lt MP
  intro j J
  exact UniformDerivativeContinuity0440.uniform D (fun T _ => ⟨point K (F T),rfl⟩)
    (Int.add_nonneg (Int.mul_nonneg C0 M0) (by decide)) (lawBound C0 M0 CK MF) J

#print axioms derivativeStock
#print axioms ordered
#print axioms tree
#print axioms stock
#print axioms all
#print axioms continuity
end CoefficientPole.ScalarODEStock0450
