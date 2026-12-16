import CompletedSequenceGeometric0155
import TaylorDerivativeCauchy0155
import DerivativeSeriesChart0155
import CompletedDerivativeJet0150
import ScaledWeightedDecay0150
set_option autoImplicit false
namespace CoefficientPole.DerivativeCofinalGuard0155
open MasonGeneralRationalABC (Row)
open ModulusZone (Value)
open RelationalTail (Family Late Cauchy lower_cutoff)
open NamedContinuity (Center)
open NamedGraph (constant Agree)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (disp)
open BernsteinLocalMargin2140 (NamedAway)
open CompletedDerivativeJet0150 (derivativeName evaluatedDerivative)
open GeometricNames0100 (Error)
open SquarefreeGuardTransfer (mag)
open SignedOrderCore (positive)

abbrev precision (s : Nat) := Int.ofNat s+1

def LateError (p q : Row) (l k : Nat) (f : Value → Value → Value)
    (a b : Value) (X Y : Family) (L : Int) : Prop :=
  ∀ m : Nat, ∃ s : Nat, ∀ t, s≤t → ∀ x y, InWindow x a b → InWindow y a b →
    Close (precision t) X (constant x) → Close (precision t) Y (constant y) →
    Error m L (evaluatedDerivative p q l k m x y) (f x y)

/-- At a fixed Taylor order, the common rational witness is chosen at
    max(cutoff, requested refinement). Each completed name retains its
    own eventual samples. -/
theorem witness (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    {f : Value → Value → Value} {L : Int} (E : LateError p q l k f a b X Y L)
    (m i : Nat) : ∃ u v, Late (derivativeName p q l k m a b X Y) i u ∧
      Late (evaluate a b f X Y) i v ∧ Error m L u v := by
  obtain ⟨s,S⟩ := E m
  let t := max i s
  have H : i≤t := Nat.le_max_left ..
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O HX (positive t)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive t)
  have E := S t (Nat.le_max_right ..) x y ⟨WX,VX⟩ ⟨WY,VY⟩ CX CY
  have R : evaluatedDerivative p q l k m x y =
    FiniteHornerModulus.eval (disp x y) (CompletedDerivativeJet0150.rational p q l k m x) := by
    unfold evaluatedDerivative
    rw [TaylorJetDerivative0150.coefficientwise]
    rfl
  exact ⟨_,_,R.symm ▸ CompletedDerivativeJet0150.witness p q l k m H ⟨WX,VX⟩ ⟨WY,VY⟩ CX CY,
    ⟨t,H,x,y,⟨WX,VX⟩,⟨WY,VY⟩,CX,CY,rfl⟩,E⟩

/-- The derived distance bound works for all independent samples after
    the larger of the two Cauchy cutoffs; the witness may be chosen
    deeper, so late rational guard checks need not be uniform in m. -/
theorem cutoff (p q : Row) (l k m : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    {f : Value → Value → Value} {L e : Int} (E : LateError p q l k f a b X Y L)
    (J : 0<e) (Gap : (4*e)*L < (2:Int)^m) {c d : Nat}
    (A : ∀ u v, Late (derivativeName p q l k m a b X Y) c u →
      Late (derivativeName p q l k m a b X Y) c v → ¬RelationalTail.Sep (2*e) v u)
    (B : ∀ u v, Late (evaluate a b f X Y) d u → Late (evaluate a b f X Y) d v →
      ¬RelationalTail.Sep (2*(2*e)) v u) :
    ∀ u v, Late (derivativeName p q l k m a b X Y) (max c d) u →
      Late (evaluate a b f X Y) (max c d) v → MovingWindow.Near e u v := by
  intro u v U V
  obtain ⟨x,y,X',Y',P⟩ := witness p q l k O HX HY E m (max c d)
  have UC := lower_cutoff (Nat.le_max_left c d) U
  have XC := lower_cutoff (Nat.le_max_left c d) X'
  have VD := lower_cutoff (Nat.le_max_right c d) V
  have YD := lower_cutoff (Nat.le_max_right c d) Y'
  have J2 := Int.mul_pos (positive 1) J
  have J4 := Int.mul_pos (positive 1) J2
  have W : (2*(2*e))*L<(2:Int)^m := by
    rwa [show (2:Int)*(2*e)=4*e by rw [←Int.mul_assoc]; rfl]
  exact TubeAtlas.near_join ⟨A x u XC UC,A u x UC XC⟩
    (TubeAtlas.near_join (GeometricNames0100.closePair J4 W P)
      ⟨B v y VD YD,B y v YD VD⟩)

theorem transfer (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {n L : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    (G : NamedAway (stockSlot q k) a b n)
    (f : Value → Value → Value) (CF : Cauchy (evaluate a b f X Y))
    (LP : 0<L) (E : LateError p q l k f a b X Y L) :
    ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m →
      Close j (derivativeName p q l k m a b X Y) (evaluate a b f X Y) :=
  CofinalError0105.converge _ _ (fun m => (CompletedDerivativeJet0150.complete p q l k m N O HX HY G).2)
    CF LP (witness p q l k O HX HY E)

theorem weightedLate (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {L : Int}
    {f : Value → Value → Value} (L0 : 0≤L)
    (E : ∀ m : Nat, ∃ s : Nat, ∀ t, s≤t → ∀ x y, InWindow x a b → InWindow y a b →
      Close (precision t) X (constant x) → Close (precision t) Y (constant y) →
      let u := evaluatedDerivative p q l k m x y
      let v := f x y
      (2:Int)^m*((2:Int)^m*mag (v.v*u.d-u.v*v.d))≤(L*(Int.ofNat m+1))*(u.d*v.d)) :
    LateError p q l k f a b X Y L := by
  intro m
  obtain ⟨s,S⟩ := E m
  exact ⟨s,fun t T x y WX WY CX CY =>
    ScaledWeightedDecay0150.convert L0 m (S t T x y WX WY CX CY)⟩


def LatePairError (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) (L : Int) : Prop :=
  ∀ m n : Nat, m≤n → ∃ s : Nat, ∀ t, s≤t → ∀ x y, InWindow x a b → InWindow y a b →
    Close (precision t) X (constant x) → Close (precision t) Y (constant y) →
    Error m L (evaluatedDerivative p q l k m x y) (evaluatedDerivative p q l k n x y)

theorem pairwise (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {n L : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    (G : NamedAway (stockSlot q k) a b n)
    (LP : 0<L) (E : LatePairError p q l k a b X Y L) :
    CompletedSequenceLimit0155.UniformCauchy (fun m => derivativeName p q l k m a b X Y) := by
  apply CompletedSequenceGeometric0155.uniform _ (fun m =>
    (CompletedDerivativeJet0150.complete p q l k m N O HX HY G).2) LP
  intro m n i B
  obtain ⟨s,S⟩ := E m n B
  let t := max i s
  have H : i≤t := Nat.le_max_left ..
  obtain ⟨x,WX,VX,CX⟩ := NamedContinuity.approximate O HX (positive t)
  obtain ⟨y,WY,VY,CY⟩ := NamedContinuity.approximate O HY (positive t)
  have R (j : Nat) : evaluatedDerivative p q l k j x y =
    FiniteHornerModulus.eval (disp x y) (CompletedDerivativeJet0150.rational p q l k j x) := by
    unfold evaluatedDerivative
    rw [TaylorJetDerivative0150.coefficientwise]
    rfl
  have W (j : Nat) := (R j).symm ▸ CompletedDerivativeJet0150.witness p q l k j H ⟨WX,VX⟩ ⟨WY,VY⟩ CX CY
  exact ⟨_,_,W m,W n,S t (Nat.le_max_right ..) x y ⟨WX,VX⟩ ⟨WY,VY⟩ CX CY⟩

theorem fromChart (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s M N : Int}
    (O : WindowSlope.le a b) (H : DerivativeSeriesChart0155.Chart p q l k a b X s M N)
    (HY : Center a b Y) :
    CompletedSequenceLimit0155.UniformCauchy (fun m => derivativeName p q l k m a b X Y) := by
  obtain ⟨HX,SP,MP,NP,G,T⟩ := H
  have S2 := Int.mul_pos (positive 1) SP
  let L := 2*(M*(2*s)*(N*(2*s)))
  have L0 : 0≤L := Int.mul_nonneg (by decide)
    (Int.mul_nonneg (Int.mul_nonneg MP (Int.le_of_lt S2)) (Int.mul_nonneg NP (Int.le_of_lt S2)))
  have LP : 0<L+1 := Int.add_pos_of_nonneg_of_pos L0 (positive 0)
  apply pairwise p q l k SP O HX HY G LP
  intro m n MN
  refine ⟨0,fun _ _ x y WX WY _ _ => ?_⟩
  obtain ⟨MB,MA,A,C⟩ := T x y WX WY
  have E := TaylorDerivativeCauchy0155.error (HigherQuotientRemainder0050.slots q k x)
    (HigherQuotientRemainder0050.slots p l x) S2 A MB MA (disp x y) C m (n-m)
  rw [Nat.add_sub_of_le MN] at E
  unfold evaluatedDerivative
  rw [TaylorJetDerivative0150.coefficientwise,TaylorJetDerivative0150.coefficientwise]
  exact Int.le_trans E (Int.mul_le_mul_of_nonneg_right (Int.le_add_of_nonneg_right (by decide : (0:Int)≤1))
    (Int.le_of_lt (Int.mul_pos (FiniteHornerModulus.eval _ _).pos (FiniteHornerModulus.eval _ _).pos)))

#print axioms witness
#print axioms cutoff
#print axioms transfer
#print axioms weightedLate
#print axioms pairwise
#print axioms fromChart
end CoefficientPole.DerivativeCofinalGuard0155
