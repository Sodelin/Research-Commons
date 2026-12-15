import RawStockHomogeneous2050
import MasonLeadTrim1445
set_option autoImplicit false
namespace CoefficientPole.RawExactDegree
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (E read)
open AdjacentSplice (Same)
open ListDegree (coefficients lastDegree last_spec last_exact)

def compact (cs : List Int) : List Int :=
  match lastDegree cs with
  | none => []
  | some n => MasonLeadTrim.trim cs (n+1)

theorem coeff (cs : List Int) (i : Nat) :
    coefficients (compact cs) i = coefficients cs i := by
  unfold compact
  split
  · next J =>
      have T := last_spec cs
      rw [J] at T
      exact (T i).symm
  · next n J =>
      exact MasonLeadTrim.trim_coeff ((last_exact cs n).mp J) i

def row (p : Row) : Row := ⟨compact p.num,p.den,p.live⟩

theorem sameRead (p : Row) (x : Value) : Same (read (row p) x) (read p x) := by
  exact CubicTiltFTC.prod rfl (MasonGuardRational.coeffEval x _ _ (coeff p.num))

private theorem lower {cs : List Int} {i : Nat} (H : coefficients cs i ≠ 0) :
    i+1 ≤ cs.length := by
  induction cs generalizing i with
  | nil => exact False.elim (H rfl)
  | cons c cs I =>
    cases i with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ i => exact Nat.succ_le_succ (I H)

private theorem requestedLength (cs : List Int) (n : Nat) (H : n≤cs.length) :
    (MasonLeadTrim.trim cs n).length=n := by
  induction cs generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ H)
  | cons c cs I =>
    cases n with
    | zero => rfl
    | succ n => exact congrArg Nat.succ (I n (Nat.le_of_succ_le_succ H))

theorem exactLength (cs : List Int) :
    (compact cs).length = match lastDegree cs with
      | none => 0
      | some n => n+1 := by
  unfold compact
  split
  · rfl
  · next n J =>
    exact requestedLength cs (n+1) (lower ((last_exact cs n).mp J).2)

theorem minimalLength {cs ds : List Int} (H : ∀ i, coefficients ds i=coefficients cs i) :
    (compact cs).length ≤ ds.length := by
  rw [exactLength]
  split
  · exact Nat.zero_le _
  · next n J =>
      exact lower (fun Z => ((last_exact cs n).mp J).2 ((H n).symm.trans Z))

theorem exactStock (v d : Int) (cs : List Int) :
    (RawNumeratorZero.stock v d (compact cs)).2 =
      d^(match lastDegree cs with | none => 0 | some n => n+1) := by
  rw [RawStockHomogeneous.denominator,exactLength]

theorem sameZero (p : Row) (x : Value) :
    (read (row p) x).v=0 ↔ (read p x).v=0 :=
  MasonSupportZero.zeroRecode (sameRead p x)

#eval (compact [3,-4,5,0,0],compact [0,0,0],compact [0,1,0])
#print axioms sameRead
#print axioms minimalLength
#print axioms exactStock
#print axioms sameZero
end CoefficientPole.RawExactDegree
