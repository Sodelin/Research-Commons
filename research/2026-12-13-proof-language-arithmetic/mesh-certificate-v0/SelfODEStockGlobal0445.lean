import SelfODEStockStep0440
import CompletedMeshSupply0425
set_option autoImplicit false
namespace CoefficientPole.SelfODEStockGlobal0445
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open FiniteIntervalBounds (Bounded)
open MovingWindow (Near atom)
open CutHost (Point less rat)
open RealGrid (guess Fine Tagged)
open RealTagTree0420 (Graph Tree)
open ExpUniform0420 (HeightWindow)
open GenericUniformFTC0430 (UniformDerivative)
open BoundedSecantLipschitz0435 (TailBound)
open UniformDerivativeContinuity0440 (selfGraph)
open NamedGraph (Agree)
open WindowSlope (le)
open CutAudit (lt)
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

private theorem seed {F : Family} (RF : Ready F) :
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
    (Step : ∀ X Y, HeightWindow l u X → HeightWindow l u Y → less X Y →
      Close r (guess X) (guess Y) → ∀ M : Int, 0≤M →
        TailBound M (guess (F X)) → TailBound (2*M+3) (guess (F Y)))
    {G : Graph} {X Y : Point} {S : Family} (T : Tree G r X Y S)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    {M : Int} (M0 : 0≤M) (MX : TailBound M (guess (F X))) :
    ∃ N : Int, M≤N ∧ ∀ Z, Between X Y Z → TailBound N (guess (F Z)) := by
  induction T generalizing M with
  | @leaf A B T V AB Fineness T0 G0 =>
    refine ⟨2*M+4,by omega,fun Z Z0 => ?_⟩
    have NZ := (RealFineClose0420.ends RP AB Fineness (tagged Z0)).1
    rw [show (2*M+4:Int)=2*M+3+1 by omega]
    apply boundBySides (S:=less A Z) (RealGrid.ready (F Z))
    · intro AZ
      exact Step A Z HX (within HX HY Z0) AZ (NamedContinuity.reverse NZ) M M0 MX
    · intro AZ
      have E : A=Z := sameUnlessOrdered (fun H => H.elim AZ Z0.1)
      rw [←E]
      exact widen (by omega) MX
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

/-- Bounded stock on the whole nondegenerate chart follows from the
    uniform y'=y certificate alone, via one constructed finite tree. -/
theorem stock {F : Point → Point} {l u : Value}
    (D : UniformDerivative (selfGraph F) F l u) (LU : lt l u) :
    ∃ M : Int, 0≤M ∧ ∀ T, HeightWindow l u T → TailBound M (guess (F T)) := by
  obtain ⟨r,RP,Step⟩ := SelfODEStockStep0440.ordered D
  obtain ⟨S,T⟩ := CompletedMeshSupply0425.supply (G:=selfGraph F) RP (CutHost.embed.mpr LU)
    (fun T => ⟨F T,rfl⟩)
  obtain ⟨M,M0,ML⟩ := seed (RealGrid.ready (F (rat l)))
  obtain ⟨N,MN,H⟩ := tree RP Step T (leftWindow l u LU) (rightWindow l u LU) M0 ML
  exact ⟨N,Int.le_trans M0 MN,H⟩

#print axioms tree
#print axioms stock
end CoefficientPole.SelfODEStockGlobal0445

