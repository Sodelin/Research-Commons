import CompletedDisplacementMargin0115
import LaurentTwoMargin0125
import CompletedConvergenceAlias0110
import CompletedSampleMargin0030
import ContractedNamedChart0105
set_option autoImplicit false
namespace CoefficientPole.CompletedTwoMargin0125
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family)
open NamedGraph (constant Agree)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open IsolatedPoleGuard0035 (Apart)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateQuotientCongr0035 (TailAway)
open SymbolicLeadingReceipt0000 (stockSlot)
open CompletedPuncturedOuter0030 (SampleAway)
open SymbolicResidual0015 (disp residual)
open RationalShiftFactor0000 (power)
open MasonGuardRational (read)
open MovingWindow (atom)
open RationalProgram (Away)
open SignedOrderCore (positive weak mulPos)
open FiniteIntervalBounds (Bounded)
local notation "M" => RealLinear.mul

def MarginEngine (q : Row) (k : Nat) : Prop :=
  ∀ x y : Value, ∀ n m : Int, 0<n → 0<m →
    Away n (power (disp x y) k) → Away m (suffix q k x y) →
    ¬Away (2*(n*m)) (residual q k x y) → Away (2*(n*m)) (read q y)

/-- Fixed chart, uniform suffix, per-endpoint displacement. A single sufficiently
    late center reading supplies the same raw denominator guard for every
    sufficiently late representative of that endpoint. -/
theorem sampleAway (q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (K : OrderAt q a b X k)
    (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (engine : MarginEngine q k) :
    ∃ r : Int, 0<r ∧ ∀ Y, Center a b Y → Close r X Y → Apart X Y → SampleAway q a b Y := by
  obtain ⟨r,R,S⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  have N4 := mulPos (positive 1) (mulPos (positive 1) N)
  refine ⟨r,R,fun Y HY XY AP => ?_⟩
  obtain ⟨j,J⟩ := S Y HY XY
  obtain ⟨m,M0,i,I⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) H.1 HY.1 AP k
  let d := 2*(m*(2*(2*n)))
  have D : 0<d := mulPos (positive 1) (mulPos M0 N4)
  obtain ⟨t,T⟩ := NamedResidualUniform0020.fixedYResidualNear q k
    (SymbolicShift0000.atNamedRoot q k K).1 d D
  let f := max t (max i j)
  have ft : t≤f := Nat.le_max_left ..
  have fi : i≤f := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have fj : j≤f := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  obtain ⟨x,L,U,CX⟩ := NamedContinuity.approximate O H (positive f)
  have trunc {Z : Family} {x : Value} {c : Nat} (C : c≤f) (R : Close (Int.ofNat f+1) Z (constant x)) :
      Close (Int.ofNat c+1) Z (constant x) :=
    clip (positive c) (Int.add_le_add_right (Int.ofNat_le.mpr C) _) R
  refine ⟨d,D,f,fun y WY CY => ?_⟩
  have P := I _ ⟨f,fi,x,y,⟨L,U⟩,WY,CX,CY,rfl⟩
  have B := J _ (CompletedSuffixQuotient0030.lift ⟨f,fj,x,y,⟨L,U⟩,WY,CX,CY,rfl⟩)
  have Q := T x y ⟨L,U⟩ WY (trunc ft CX)
  exact engine x y m _ M0 N4 P B (MarginScaleTransfer.zero_near.mp ⟨Q.2,Q.1⟩)


theorem completed (q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (O : WindowSlope.le a b) (H : Center a b X) (K : OrderAt q a b X k)
    (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ r : Int, 0<r ∧ ∀ Y, Center a b Y → Close r X Y → Apart X Y →
      NamedMultiplicity2315.TailAway q a b Y := by
  obtain ⟨r,R,S⟩ := sampleAway q k O H K N G
    (fun x y _ _ N MP P Q E => LaurentTwoMargin0125.readAwayNot q k x y N MP P Q E)
  exact ⟨r,R,fun Y HY CY AP => (CompletedSampleMargin0030.iffTailAway q).mp (S Y HY CY AP)⟩


theorem atRoot (q : Row) (k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v n, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      RootAt q u v X ∧ OrderAt q u v X k ∧ 0<n ∧
      BernsteinLocalMargin2140.NamedAway (stockSlot q k) u v n ∧
      ∀ Y, Center u v Y → Apart X Y → NamedMultiplicity2315.TailAway q u v Y := by
  obtain ⟨s,t,n,A,B,C,ST,W,N,G,_,_⟩ := SymbolicLeadingReceipt0000.model q q q k Q (weak AB) D K
  have inc (x : Value) (J : InWindow x s t) : InWindow x a b :=
    ⟨Spike.Stack.transV A J.1,Spike.Stack.transV J.2 C⟩
  have E (f : Row) := NamedRootWindow2230.root_iff f a b s t X inc (weak AB) B D.1 W
  have DR := (E q).mp D
  have KR : OrderAt q s t X k := ⟨fun i J => (E _).mp (K.1 i J),fun J => K.2 ((E _).mpr J)⟩
  obtain ⟨r,R,V⟩ := completed q k B W KR N G
  obtain ⟨u,v,U,UV,VT,T,WX,_,_,L⟩ := RemovableLocalGuard2335.relativeChart B W (mulPos (positive 1) R)
  have inc' (x : Value) (J : InWindow x u v) : InWindow x s t :=
    ⟨Spike.Stack.transV U J.1,Spike.Stack.transV J.2 VT⟩
  have E' (f : Row) := NamedRootWindow2230.root_iff f s t u v X inc' B UV W WX
  have KU : OrderAt q u v X k := ⟨fun i J => (E' _).mp (KR.1 i J),fun J => KR.2 ((E' _).mpr J)⟩
  refine ⟨u,v,n,Spike.Stack.transV A U,T (ST AB),Spike.Stack.transV VT C,
    (E' q).mp DR,KU,N,CompletedConvergenceAlias0110.retainNamedGuard G inc',fun Y HY AP => ?_⟩
  have HY' : Center s t Y :=
    ⟨HY.1,HY.2.1,
      fun x H => HY.2.2.1 x (Int.lt_of_not_ge (fun F => Int.not_le_of_gt H (Spike.Stack.transV U F))),
      fun x H => HY.2.2.2 x (Int.lt_of_not_ge (fun F => Int.not_le_of_gt H (Spike.Stack.transV F VT)))⟩
  have CXY := CompletedConvergenceAlias0110.allCentersClose UV R L Y HY
  obtain ⟨m,MP,j,J⟩ := CompletedSampleMargin0030.ofTailAway q (V Y HY' CXY AP)
  exact (CompletedSampleMargin0030.iffTailAway q).mp ⟨m,MP,j,fun y WY CY => J y (inc' y WY) CY⟩

#print axioms sampleAway
#print axioms completed
#print axioms atRoot
end CoefficientPole.CompletedTwoMargin0125
