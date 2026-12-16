import CompletedPuncturedCauchy0030
import CompletedSampleMargin0030
import CompletedSuffixQuotient0030
import ExactPoleCorrection0030
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleIdentity0035
open ModulusZone (Value)
open MovingWindow (atom Near)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (constant Agree)
open MetricChart (Close)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open SymbolicLeadingReceipt0000 (stockSlot)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedBivariatePolynomial0030 (evaluate)
open NamedLeadingBivariate0010 (suffix)
open RationalProgram (Away)
open SquarefreeGuardTransfer (mag)
open SymbolicResidual0015 (residual)

local notation "Raw" => NamedSynchronized0020.normalized
local notation "Reg" => NamedLeadingBivariate0010.leading

private theorem neq {v : Value} {n : Int} (P : 0<n) (H : Away n v) : v.v≠0 := by
  have A := (SquarefreeGuardTransfer.away_mag P).mp H
  intro J
  simp [J,mag] at A
  exact Int.not_le_of_gt v.pos A

/-- At a single independently completed punctured endpoint Y, raw
    normalization and the regularized suffix quotient have exactly the
    same value as names. Sample guards are needed only on their tails. -/
theorem agree (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      CompletedPuncturedOuter0030.SampleAway q a b Y →
      Supply (evaluate a b (Raw p q k) X Y) ∧ Cauchy (evaluate a b (Raw p q k) X Y) ∧
      Supply (evaluate a b (Reg p q k) X Y) ∧ Cauchy (evaluate a b (Reg p q k) X Y) ∧
      Agree (evaluate a b (Raw p q k) X Y) (evaluate a b (Reg p q k) X Y) := by
  obtain ⟨m,M,T⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H.1
  have N4 := mulPos (positive 1) (mulPos (positive 1) N)
  refine ⟨m,M,fun Y HY C D => ?_⟩
  obtain ⟨RS,RC⟩ := CompletedPuncturedCauchy0030.complete p q k O H.1 HY D
  obtain ⟨g,Guard⟩ := T Y HY C
  have SGuard : ∀ v, Late (evaluate a b (suffix q k) X Y) g v → Away (2*(2*n)) v :=
    fun v V => Guard v (CompletedSuffixQuotient0030.lift V)
  obtain ⟨SS,SC⟩ := NamedBivariateGuard0030.completion O H.1 HY
    (FiniteQuotientModulus.horner (coefficients p)).flip
    (NamedLeadingBivariate0010.suffixControl q k) N4 ⟨g,SGuard⟩
  obtain ⟨d,DP,s,GuardD⟩ := D
  obtain ⟨u,U,F⟩ := (FiniteQuotientModulus.horner (a:=a) (b:=b) (coefficients p)).bound
  have core (j : Int) (J : 0<j) :
      ∃ i, ∀ v w, Late (evaluate a b (Raw p q k) X Y) i v →
        Late (evaluate a b (Reg p q k) X Y) i w → Near j v w := by
    have P := mulPos (positive 1) J
    obtain ⟨r,R⟩ := SC (2*j) P
    let e := (((2*j)*u)*(2*(2*n)))*d
    have EP : 0<e := mulPos (mulPos (mulPos P U) N4) DP
    obtain ⟨t,Small⟩ := NamedResidualUniform0020.fixedYResidualNear q k
      (SymbolicShift0000.atNamedRoot q k K).1 e EP
    let i := (g+s)+(r+t)
    have ig : g≤i := Nat.le_trans (Nat.le_add_right g s) (Nat.le_add_right (g+s) (r+t))
    have is : s≤i := Nat.le_trans (Nat.le_add_left s g) (Nat.le_add_right (g+s) (r+t))
    have ir : r≤i := Nat.le_trans (Nat.le_add_right r t) (Nat.le_add_left (r+t) (g+s))
    have it : t≤i := Nat.le_trans (Nat.le_add_left t r) (Nat.le_add_left (r+t) (g+s))
    refine ⟨i,?_⟩
    rintro _ w ⟨l,I,x,y,WX,WY,CX,CY,rfl⟩ B
    have clip {r : Nat} (P : r≤i) {V : Family} {z : Value}
        (H : Close (Int.ofNat l+1) V (constant z)) : Close (Int.ofNat r+1) V (constant z) :=
      NamedContinuity.clip (positive r) (Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans P I)) _) H
    have GB := SGuard _ ⟨l,Nat.le_trans ig I,x,y,WX,WY,CX,CY,rfl⟩
    have GD := GuardD y WY (clip is CY)
    have SR : ¬Away e (residual q k x y) := by
      have N := Small x y WX WY (clip it CX)
      exact MarginScaleTransfer.zero_near.mp ⟨N.2,N.1⟩
    have A := ExactPoleCorrection0030.fromTwoMargins P U N4 DP
      (BoundedPoleError0000.boundMag (F y y WY WY)) GD GB SR
      (SymbolicResidual0015.crossCorrection p q k x y (neq DP GD) (neq N4 GB))
    have L : Late (evaluate a b (Reg p q k) X Y) r (Reg p q k x y) :=
      ⟨l,Nat.le_trans ir I,x,y,WX,WY,CX,CY,rfl⟩
    have B' := lower_cutoff ir B
    exact TubeAtlas.near_join A ⟨R _ _ B' L,R _ _ L B'⟩
  exact ⟨RS,RC,SS,SC,fun j J => by
    obtain ⟨i,T⟩ := core j J
    exact ⟨i,fun _ _ A B => (T _ _ A B).2⟩,fun j J => by
    obtain ⟨i,T⟩ := core j J
    exact ⟨i,fun _ _ A B => (T _ _ B A).1⟩⟩

#print axioms agree
end CoefficientPole.CompletedPoleIdentity0035
