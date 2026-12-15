import ComputedGuardBudget1940
set_option autoImplicit false
namespace CoefficientPole.BezoutPairedMargin2305
open ModulusZone (Value)
open AdjacentSplice (Same)
open MovingWindow (atom)
open EndpointMotion (add)
open RealLinear (mul)
open RationalProgram (Away)
open SquarefreeGuardTransfer (mag away_mag)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)
open MasonGuardBezout (leftCoeff rightCoeff derivative)
open MasonSupportBezout (exactBezout)
open ComputedGuardBudget (rowBound)
open WindowOscillation (InWindow)

/-- Both magnitudes cannot fall below their reciprocal thresholds at
    the same rational sample. The theorem needs only one evaluated
    normalized Bézout receipt, with no completed roots or compactness. -/
theorem dichotomy {U S V T : Value} {m n : Int} (M : 0<m) (N : 0<n)
    (E : Same (add (RealLinear.mul U S) (RealLinear.mul V T)) (atom 1))
    (UB : PoleFixture.Box m U) (VB : PoleFixture.Box n V) :
    Away (2*m) S ∨ Away (2*n) T := by
  by_cases Q : S.d≤(2*m)*mag S.v
  · exact Or.inl ((away_mag (Int.mul_pos (by decide) M)).mpr Q)
  · exact Or.inr (BezoutTaylorReserve.slope_from_sample N E UB VB
      (Int.le_of_lt (Int.lt_of_not_ge Q)))

inductive Kind where
  | valuePositive | valueNegative | slopePositive | slopeNegative
deriving DecidableEq, Repr

def Readout (m n : Int) (S T : Value) : Kind → Prop
  | .valuePositive => S.d≤(2*m)*S.v
  | .valueNegative => S.d≤(2*m)*(-S.v)
  | .slopePositive => T.d≤(2*n)*T.v
  | .slopeNegative => T.d≤(2*n)*(-T.v)

/-- The branches compare integers and choose signs at the sample.
    A signed receipt is carried with the returned tag. -/
def classify {U S V T : Value} {m n : Int} (M : 0<m) (N : 0<n)
    (E : Same (add (RealLinear.mul U S) (RealLinear.mul V T)) (atom 1))
    (UB : PoleFixture.Box m U) (VB : PoleFixture.Box n V) :
    {h : Kind // Readout m n S T h} :=
  if P : S.d≤(2*m)*S.v then ⟨.valuePositive,P⟩
  else if Q : S.d≤(2*m)*(-S.v) then ⟨.valueNegative,Q⟩
  else if R : T.d≤(2*n)*T.v then ⟨.slopePositive,R⟩
  else ⟨.slopeNegative,
    (((dichotomy M N E UB VB).resolve_left (fun H => H.elim P Q)).resolve_left R)⟩

def leftBound {p : Row} (B : Basis p.num) (a b : Value) : Int :=
  rowBound a b (leftCoeff (exactBezout B))
def rightBound {p : Row} (B : Basis p.num) (a b : Value) : Int :=
  rowBound a b (rightCoeff (exactBezout B))

theorem pointwise {p : Row} (B : Basis p.num) (a b x : Value) (I : InWindow x a b) :
    Away (2*leftBound B a b) (read (support B) x) ∨
    Away (2*rightBound B a b) (read (derivative B) x) :=
  dichotomy (ComputedGuardBudget.row_live _ _ _) (ComputedGuardBudget.row_live _ _ _)
    (MasonGuardBezout.normalized B x) (ComputedGuardBudget.row_bound _ _ _ _ I)
    (ComputedGuardBudget.row_bound _ _ _ _ I)

def sample {p : Row} (B : Basis p.num) (a b x : Value) (I : InWindow x a b) :
    {h : Kind // Readout (leftBound B a b) (rightBound B a b)
      (read (support B) x) (read (derivative B) x) h} :=
  classify (ComputedGuardBudget.row_live _ _ _) (ComputedGuardBudget.row_live _ _ _)
    (MasonGuardBezout.normalized B x) (ComputedGuardBudget.row_bound _ _ _ _ I)
    (ComputedGuardBudget.row_bound _ _ _ _ I)

example : (classify (U:=atom 0) (S:=atom 0) (V:=atom 1) (T:=atom 1) (m:=1) (n:=1)
    (by decide) (by decide) (by rfl) ⟨by decide,by decide⟩ ⟨by decide,by decide⟩).val =
    .slopePositive := by decide

open MasonGuardBezout (intRow)
open StockPolynomialPacking (Bezout)

theorem normalizedRows {f g : List Int} (B : Bezout f g) (x : Value) :
    Same (add (RealLinear.mul (read (leftCoeff B) x) (read (intRow f) x))
      (RealLinear.mul (read (rightCoeff B) x) (read (intRow g) x))) (atom 1) := by
  have A (p : List Int) : Same (read (intRow p) x) (MasonGuardRational.E x p) := by
    simp [MasonGuardRational.read,Same,RealLinear.mul,intRow]
  exact AdjacentSplice.same_trans (GaugeReplay.carryAdd
    (CubicTiltFTC.prod rfl (A f)) (CubicTiltFTC.prod rfl (A g))) (MasonGuardBezout.normalizeE B x)

def dream : Bezout [1,-2,0,1] [-2,0,3] where
  stock := -5
  live := by decide
  u := [27,36]
  v := [16,-9,-12]
  exact i := by
    have E : ∀ j : Nat, j<7 →
        ListDegree.coefficients (IntegerRowArithmetic.plus
          (IntegerRowArithmetic.product [1,-2,0,1] [27,36])
          (IntegerRowArithmetic.product [-2,0,3] [16,-9,-12])) j =
        ListDegree.coefficients [-5] j := by
      intro j J
      have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases J : i<7
    · exact E i J
    · have B : i=i-7+7 := by omega
      rw [B]
      rfl

def dreamTag (x : Value) (X : InWindow x (atom (-2)) (atom 2)) : Kind :=
  (classify (ComputedGuardBudget.row_live (atom (-2)) (atom 2) (leftCoeff dream))
    (ComputedGuardBudget.row_live (atom (-2)) (atom 2) (rightCoeff dream))
    (normalizedRows dream x) (ComputedGuardBudget.row_bound _ _ _ _ X)
    (ComputedGuardBudget.row_bound _ _ _ _ X)).val

#eval dreamTag (atom 1) ⟨by decide,by decide⟩
#eval dreamTag (atom 0) ⟨by decide,by decide⟩

#print axioms dream
#print axioms dreamTag
#print axioms dichotomy
#print axioms classify
#print axioms pointwise
#print axioms sample
end CoefficientPole.BezoutPairedMargin2305
