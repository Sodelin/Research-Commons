import GuardedNextCoefficient0040
set_option autoImplicit false
namespace CoefficientPole.HigherStockGuard0050
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedBivariateQuotientCongr0035 (TailAway)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedLeadingBivariate0010 (suffix suffixControl)
open SquarefreeGuardTransfer (power scalePower power_guard away_product)
open FiniteQuotientModulus (Control)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
local notation "M" => RealLinear.mul
variable {a b : Value}

def denominator (q : Row) (k r s : Nat) (x y : Value) : Value :=
  M (power (suffix q k x y) r) (power (suffix q k x x) s)

def index (n : Int) (r s : Nat) : Int := scalePower (2*(2*n)) r * scalePower (2*n) s

theorem indexPos {n : Int} (N : 0<n) (r s : Nat) : 0<index n r s := by
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  have unit (z : Int) (Z : 0<z) : RationalProgram.Away z (atom 1) :=
    .inl (by change (1:Int)≤z*1; simpa using Z)
  exact mulPos (power_guard N4 (unit _ N4) r).1 (power_guard N2 (unit _ N2) s).1

private theorem diag {F : Value → Value → Value} (C : Control F a b) :
    Control (fun x _ => F x x) a b := by
  obtain ⟨N,P,B⟩ := C.bound
  refine ⟨⟨N,P,fun x _ W _ => B x x W W⟩,?_⟩
  intro j J
  obtain ⟨i,I,H⟩ := C.near j J
  exact ⟨i,I,fun _ _ _ _ X _ Y _ G _ => H _ _ _ _ X X Y Y G G⟩

private theorem powerControl {F : Value → Value → Value} (C : Control F a b) (r : Nat) :
    Control (fun x y => power (F x y) r) a b := by
  induction r with
  | zero =>
    have B := FiniteScalarModulus.major_bounds (atom 1)
    refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,?_⟩
    intro j J
    have H : ¬RelationalTail.Sep j (atom 1) (atom 1) :=
      fun e => noLt (refl _) (RelationalTail.pos J e)
    exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩
  | succ r ih => exact C.product ih

theorem control (q : Row) (k r s : Nat) : Control (denominator q k r s) a b :=
  (powerControl (suffixControl q k) r).product (powerControl (diag (suffixControl q k)) s)

/-- Every mixed power of the deflated denominator at the endpoint and at
    the center inherits a tail guard from the same nonzero center slot. -/
theorem guard (q : Row) (k r s : Nat) {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
       TailAway (denominator q k r s) a b X Y (index n r s) := by
  obtain ⟨m,P,S⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  obtain ⟨d,D⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  refine ⟨m,P,fun Y CY A => ?_⟩
  obtain ⟨e,E⟩ := S Y CY A
  refine ⟨max d e,?_⟩
  rintro _ ⟨i,I,x,y,WX,WY,CX,CY,rfl⟩
  have FX : Late (evaluate a b (suffix q k) X Y) (max d e) (suffix q k x y) :=
    ⟨i,I,x,y,WX,WY,CX,CY,rfl⟩
  have FY : Late (NamedBridge0005.joint a b (suffix q k) X) d (suffix q k x x) :=
    ⟨i,Nat.le_trans (Nat.le_max_left ..) I,x,x,WX,WX,CX,CX,rfl⟩
  obtain ⟨P1,A1⟩ := power_guard N4
    (E _ (lower_cutoff (Nat.le_max_right ..) (CompletedSuffixQuotient0030.lift FX))) r
  obtain ⟨P2,A2⟩ := power_guard N2 (D _ FY) s
  exact away_product P1 P2 A1 A2

theorem complete (q : Row) (k r s : Nat) {F : Value → Value → Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (CF : Control F a b)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (evaluate a b (quotient F (denominator q k r s)) X Y) ∧
      Cauchy (evaluate a b (quotient F (denominator q k r s)) X Y) := by
  obtain ⟨m,P,S⟩ := guard q k r s N O H G
  exact ⟨m,P,fun Y CY CYX =>
    NamedBivariateGuard0030.completion O H CY CF (control q k r s) (indexPos N r s) (S Y CY CYX)⟩

theorem continuous (q : Row) (k r s : Nat) {F : Value → Value → Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X) (CF : Control F a b)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) (j : Int) (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Close j (evaluate a b (quotient F (denominator q k r s)) X Y)
              (evaluate a b (quotient F (denominator q k r s)) X X) := by
  obtain ⟨s₀,S,D⟩ := guard q k r s N O H G
  have C := indexPos N r s
  have J2 := mulPos (positive 1) J
  have CG := control (a:=a) (b:=b) q k r s
  obtain ⟨L,LP,FB⟩ := CF.bound
  obtain ⟨u,U,A⟩ := ContinuousRegularization0040.atCenter _ CF H (mulPos J2 C)
  obtain ⟨v,V,B⟩ := ContinuousRegularization0040.atCenter _ CG H
    (mulPos (mulPos J2 LP) (mulPos C C))
  let m := max s₀ (max u v)
  have sm : s₀≤m := Int.le_max_left ..
  have um : u≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have vm : v≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  have Diag := D X H (NamedContinuity.close_of_agree ⟨H.2.1,H.2.1⟩ S)
  exact ⟨m,Int.lt_of_lt_of_le S sm,fun Y CY EY =>
    GuardedQuotientClose0040.compare FB C J (D Y CY (clip S sm EY)) Diag
      (A Y CY (clip U um EY)) (B Y CY (clip V vm EY))⟩

#print axioms guard
#print axioms complete
#print axioms continuous
end CoefficientPole.HigherStockGuard0050
