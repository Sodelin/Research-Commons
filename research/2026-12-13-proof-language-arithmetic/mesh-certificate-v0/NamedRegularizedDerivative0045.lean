import EscapingNoCompletion2335
import GuardedNextCoefficient0040
import SymbolicQuotientSecant0040
import CompletedPoleMagnitude0040
set_option autoImplicit false
namespace CoefficientPole.NamedRegularizedDerivative0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix)
open SymbolicResidual0015 (disp)
open SymbolicQuotientIncrement0040 (cross stock)
open SymbolicLeadingReceipt0000 (stockSlot)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteQuotientModulus (Control)
open MetricChart (Close)
open SignedOrderCore PairArithmetic
open SquarefreeGuardTransfer (mag)
local notation "M" => RealLinear.mul

def value (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) :=
  evaluate a b (quotient (suffix p l) (suffix q k)) X Y

def divided (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) :=
  evaluate a b (quotient (cross p q l k) (stock q k)) X Y

private theorem fst {a b : Value} : Control (fun x _ => x) a b := by
  obtain ⟨n,N,B⟩ := CubicTiltFTC.major a b
  exact ⟨⟨n,N,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩

private theorem tailBound {X : Family} (S : Supply X) (C : Cauchy X) :
    ∃ n : Int, 0<n ∧ ∃ i : Nat, ∀ v, Late X i v → FiniteIntervalBounds.Bounded n v := by
  obtain ⟨n,i,B⟩ := EscapingNoCompletion2335.cauchyBound S C
  obtain ⟨v,V⟩ := S i
  have N : 0≤n := by
    apply Int.le_of_mul_le_mul_right _ v.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le v.v.natAbs) (B v V)
  refine ⟨n+1,by omega,i,fun v V => ?_⟩
  apply RationalProgram.box.mpr
  have R := B v V
  have L : v.v ≤ mag v.v := Int.le_natAbs
  have G : -v.v ≤ mag v.v := by
    have H : -v.v ≤ mag (-v.v) := Int.le_natAbs
    unfold mag at H ⊢
    rwa [Int.natAbs_neg] at H
  have P : n*v.d ≤ (n+1)*v.d := Int.mul_le_mul_of_nonneg_right (by omega) (weak v.pos)
  exact ⟨by have H := Int.le_trans (Int.le_trans G R) P; omega,Int.le_trans (Int.le_trans L R) P⟩

private theorem productCauchy {X Y : Family} (SX : Supply X) (SY : Supply Y) (CX : Cauchy X) (CY : Cauchy Y) :
    Cauchy (RealLinear.product X Y) := by
  obtain ⟨a,A,l,L⟩ := tailBound SX CX
  obtain ⟨b,B,r,R⟩ := tailBound SY CY
  intro j J
  have P := mulPos (positive 1) J
  obtain ⟨s,S⟩ := CX ((2*j)*b) (mulPos P B)
  obtain ⟨t,T⟩ := CY ((2*j)*a) (mulPos P A)
  let h := (l+r)+(s+t)
  have ll : l≤h := Nat.le_trans (Nat.le_add_right l r) (Nat.le_add_right ..)
  have rr : r≤h := Nat.le_trans (Nat.le_add_left r l) (Nat.le_add_right ..)
  have ss : s≤h := Nat.le_trans (Nat.le_add_right s t) (Nat.le_add_left ..)
  have tt : t≤h := Nat.le_trans (Nat.le_add_left t s) (Nat.le_add_left ..)
  refine ⟨h,?_⟩
  rintro _ _ ⟨n,N,x,y,U,V,rfl⟩ ⟨m,P,u,v,G,H,rfl⟩
  have down {F : Family} {k : Nat} {w : Value} {j : Nat} (K : k≤h) (Z : h≤j) (W : Late F j w) :=
    lower_cutoff (Nat.le_trans K Z) W
  exact (FiniteProductModulus.bounded_product_near J (L u (down ll P G)) (R y (down rr N V))
    ⟨S _ _ (down ss P G) (down ss N U),S _ _ (down ss N U) (down ss P G)⟩
    ⟨T _ _ (down tt P H) (down tt N V),T _ _ (down tt N V) (down tt P H)⟩).2

/-- The two independently computed value names have exact increment
    equal to the product of the completed displacement and divided read. -/
theorem derivative (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Agree (PrimitiveIncrement.difference (value p q l k a b X Y) (value p q l k a b X X))
        (RealLinear.product (evaluate a b disp X Y) (divided p q l k a b X Y)) := by
  obtain ⟨m,MP,F⟩ := GuardedNextCoefficient0040.stockGuard q k N O H G
  obtain ⟨s,SP,V⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  refine ⟨max m s,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun Y HY XY => ?_⟩
  have CC := NamedContinuity.clip MP (Int.le_max_left ..) XY
  have SV := NamedContinuity.clip SP (Int.le_max_right ..) XY
  have XX := NamedContinuity.close_of_agree (X:=X) ⟨H.2.1,H.2.1⟩ SP
  have readSupply (Z : Family) (HZ : Center a b Z) (C : Close s X Z) :
      Supply (value p q l k a b X Z) ∧ Cauchy (value p q l k a b X Z) := by
    obtain ⟨i,I⟩ := V Z HZ C
    exact NamedBivariateGuard0030.completion O H HZ (NamedLeadingBivariate0010.suffixControl p l)
      (NamedLeadingBivariate0010.suffixControl q k) N4 ⟨i,fun v W => I v (CompletedSuffixQuotient0030.lift W)⟩
  obtain ⟨SF,CF⟩ := readSupply Y HY SV
  obtain ⟨S0,C0⟩ := readSupply X H XX
  have SS := F Y HY CC
  obtain ⟨SQ,CQ⟩ := SymbolicQuotientIncrement0040.candidateCompletion p q l k O H HY (mulPos N4 N2) SS
  obtain ⟨SD,CD⟩ := NamedBivariatePolynomial0030.completion (F:=disp) (fst.flip.sum fst.reflect) O H HY
  have SA := PrimitiveIncrement.supply SF S0
  have CA := PrimitiveIncrement.below CF C0
  have SB := RealLinear.supply (RealLinear.center _ _) SD SQ
  have CB := productCauchy SD SQ CD CQ
  apply (RelationalTail.same_iff SA SB CA CB).mpr (JoinAudit.exact_enough SA SB CA CB ?_)
  obtain ⟨g,GS⟩ := SS
  intro i
  let j := i+g
  obtain ⟨x,WX,UX,CX⟩ := NamedContinuity.approximate O H (positive j)
  obtain ⟨y,WY,UY,CY⟩ := NamedContinuity.approximate O HY (positive j)
  have late (F : Value → Value → Value) : Late (evaluate a b F X Y) i (F x y) :=
    ⟨j,Nat.le_add_right ..,x,y,⟨WX,UX⟩,⟨WY,UY⟩,CX,CY,rfl⟩
  have diag (F : Value → Value → Value) : Late (evaluate a b F X X) i (F x x) :=
    ⟨j,Nat.le_add_right ..,x,x,⟨WX,UX⟩,⟨WX,UX⟩,CX,CX,rfl⟩
  have A := GS _ ⟨j,Nat.le_add_left ..,x,y,⟨WX,UX⟩,⟨WY,UY⟩,CX,CY,rfl⟩
  have P := (SquarefreeGuardTransfer.away_mag (mulPos N4 N2)).mp A
  have D : (stock q k x y).v≠0 := by
    intro E; simp [E,mag] at P
    exact Int.not_le_of_gt (stock q k x y).pos P
  have B1 : (suffix q k x y).v≠0 := fun E => D (by simp [stock,RealLinear.mul,E])
  have B2 : (suffix q k x x).v≠0 := fun E => D (by simp [stock,RealLinear.mul,E])
  exact ⟨_,_,PrimitiveIncrement.late.mpr ⟨_,_,late _,diag _,rfl⟩,
    (RealLinear.center _ _).pack _ _ _ (late disp) (late _),
    SymbolicQuotientSecant0040.exactChange p q l k x y B1 B2⟩

#print axioms derivative
end CoefficientPole.NamedRegularizedDerivative0045
