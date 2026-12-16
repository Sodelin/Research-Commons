import CompletedPoleAlgebraic0035
import CompletedPoleLocal0030
set_option autoImplicit false
namespace CoefficientPole.NonzeroLeadingPole0040
open ModulusZone (Value)
open MovingWindow (Near)
open RelationalTail (Family Late Supply Cauchy Sep lower_cutoff)
open NamedContinuity (Center)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open FiniteHornerModulus (eval)
open RationalProgram (Away inv)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open NamedDerivativeOrder2320 (derivativeRow)
open NamedBivariatePolynomial0030 (evaluate)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic

local notation "Stock" => ReducedCompletionAgreement2330.raw
local notation "Raw" => NamedSynchronized0020.normalized
local notation "M" => RealLinear.mul

def PositiveTail (d : Int) (X : Family) : Prop :=
  ∃ i, ∀ v, Late X i v → v.d ≤ d*v.v

def NegativeTail (d : Int) (X : Family) : Prop :=
  ∃ i, ∀ v, Late X i v → v.d ≤ d*(-v.v)

private theorem denominatorNonzero {v : Value} {d : Int} (D : 0<d) (A : Away d v) : v.v≠0 := by
  have B := (SquarefreeGuardTransfer.away_mag D).mp A
  intro H
  simp [H,SquarefreeGuardTransfer.mag] at B
  exact Int.not_le_of_gt v.pos B

theorem stockAway (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family}
    (P : NamedMultiplicity2315.TailAway p a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ d : Int, 0<d ∧ ∃ i : Nat, ∀ v, Late (Stock p (stockSlot q k) a b X) i v → Away d v := by
  obtain ⟨e,E,i,A⟩ := P
  obtain ⟨h,H,B⟩ := (FiniteQuotientModulus.horner (a:=a) (b:=b) (coefficients (stockSlot q k))).bound
  refine ⟨e*h,mulPos E H,i,?_⟩
  rintro _ ⟨s,S,y,W,C,rfl⟩
  let d := eval y (coefficients (stockSlot q k))
  let v := eval y (coefficients p)
  have DN := denominatorNonzero N (BernsteinNamedFTC2145.transfer N G y W)
  have A' := SquarefreeGuardTransfer.same_away E (MasonGuardPacket.readPacket p y).symm
    (A _ ⟨s,S,y,W,C,rfl⟩)
  have id : AdjacentSplice.Same v (M (M v (inv d)) d) := by
    apply AdjacentSplice.same_trans (CancelledHoleAudit2325.cancel_mul_inv d v DN).symm
    simp [AdjacentSplice.Same,RealLinear.mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  exact SquarefreeGuardTransfer.factor_guard E H id A' (BoundedPoleError0000.boundMag (B y y W W))

/-- A supplied Cauchy family with a gap around zero has one stable sign;
    signs cannot oscillate once the comparison resolves the margin. -/
theorem sign {X : Family} (S : Supply X) (C : Cauchy X) {d : Int} (D : 0<d)
    (A : ∃ i : Nat, ∀ v, Late X i v → Away d v) : PositiveTail d X ∨ NegativeTail d X := by
  obtain ⟨i,I⟩ := A
  obtain ⟨j,J⟩ := C d D
  obtain ⟨x,H⟩ := S (i+j)
  have X' := I x (lower_cutoff (Nat.le_add_right i j) H)
  have L := lower_cutoff (Nat.le_add_left j i) H
  have posSep {x y : Value} (A : x.d ≤ d*x.v) (B : y.v ≤ 0) : Sep d y x := by
    unfold RelationalTail.Sep
    have HB := Int.mul_nonpos_of_nonpos_of_nonneg B (Int.le_of_lt x.pos)
    have Z : x.v*y.d ≤ x.v*y.d-y.v*x.d := by omega
    calc
      _ = x.d*y.d := Int.mul_comm _ _
      _ ≤ (d*x.v)*y.d := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt y.pos)
      _ = d*(x.v*y.d) := Int.mul_assoc _ _ _
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left Z (Int.le_of_lt D)
  have negSep {x y : Value} (A : x.d ≤ d*(-x.v)) (B : 0≤y.v) : Sep d x y := by
    unfold RelationalTail.Sep
    have HB := Int.mul_nonneg B (Int.le_of_lt x.pos)
    have Z : -(x.v*y.d) ≤ y.v*x.d-x.v*y.d := by omega
    calc
      _ ≤ (d*(-x.v))*y.d := Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt y.pos)
      _ = d*(-(x.v*y.d)) := by rw [Int.mul_assoc,Int.neg_mul]
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left Z (Int.le_of_lt D)
  rcases X' with X'|X'
  · left
    refine ⟨i+j,fun y Y => ?_⟩
    rcases I y (lower_cutoff (Nat.le_add_right i j) Y) with G|G
    · exact G
    · have YN : y.v ≤ 0 := by have Z := reflectPos D (tri y.pos G); omega
      exact (J x y L (lower_cutoff (Nat.le_add_left j i) Y) (posSep X' YN)).elim
  · right
    refine ⟨i+j,fun y Y => ?_⟩
    rcases I y (lower_cutoff (Nat.le_add_right i j) Y) with G|G
    · have YP := Int.le_of_lt (reflectPos D (tri y.pos G))
      exact (J y x (lower_cutoff (Nat.le_add_left j i) Y) L (negSep X' YP)).elim
    · exact G

theorem stockSign (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b) (H : Center a b X)
    (P : NamedMultiplicity2315.TailAway p a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ d : Int, 0<d ∧ (PositiveTail d (Stock p (stockSlot q k) a b X) ∨
      NegativeTail d (Stock p (stockSlot q k) a b X)) := by
  obtain ⟨d,D,A⟩ := stockAway p q k N P G
  obtain ⟨S,C,_,_⟩ := NamedQuotient.completion (coefficients p) (coefficients (stockSlot q k))
    O N (BernsteinNamedFTC2145.transfer N G) H
  exact ⟨d,D,sign S C D A⟩
#print axioms stockAway
#print axioms stockSign
end CoefficientPole.NonzeroLeadingPole0040
