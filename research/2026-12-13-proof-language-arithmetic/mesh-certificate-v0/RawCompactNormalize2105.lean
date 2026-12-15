import RawExactDegree2100
import NormalizeStock2020
import SquarefreeGuardTransfer1900
set_option autoImplicit false
namespace CoefficientPole.RawCompactNormalize2105
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open ListDegree (coefficients)
open RawExactDegree (compact coeff minimalLength)
open NormalizeStock2020 (normalize)
open RationalProgram (Away)

def prepare (p : Row) : Row := RawExactDegree.row (normalize p)

theorem positive (p : Row) : 0 < (prepare p).den := NormalizeStock2020.positive p

theorem sameRead (p : Row) (x : Value) : AdjacentSplice.Same (read (prepare p) x) (read p x) :=
  AdjacentSplice.same_trans (RawExactDegree.sameRead _ x) (NormalizeStock2020.sameRead p x)

theorem sameZero (p : Row) (x : Value) : (read (prepare p) x).v=0 ↔ (read p x).v=0 :=
  MasonSupportZero.zeroRecode (sameRead p x)

theorem sameAway (p : Row) (x : Value) {k : Int} (h : 0 < k) :
    Away k (read (prepare p) x) ↔ Away k (read p x) :=
  ⟨SquarefreeGuardTransfer.same_away h (sameRead p x),
   SquarefreeGuardTransfer.same_away h (sameRead p x).symm⟩

private theorem extList (cs ds : List Int) (L : cs.length = ds.length)
    (H : ∀ i, coefficients cs i = coefficients ds i) : cs = ds := by
  induction cs generalizing ds with
  | nil => cases ds <;> first | rfl | contradiction
  | cons c cs ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      have E : c = d := H 0
      rw [E]
      exact congrArg (List.cons d)
        (ih ds (Nat.succ.inj L) (fun i => H (i+1)))

theorem compactUnique {cs ds : List Int} (H : ∀ i, coefficients cs i = coefficients ds i) :
    compact cs = compact ds :=
  extList _ _ (Nat.le_antisymm
    (minimalLength (fun i => (coeff ds i).trans (H i).symm))
    (minimalLength (fun i => (coeff cs i).trans (H i))))
    (fun i => (coeff cs i).trans ((H i).trans (coeff ds i).symm))

theorem idem (p : Row) : prepare (prepare p) = prepare p := by
  unfold prepare
  have F : normalize (RawExactDegree.row (normalize p)) = RawExactDegree.row (normalize p) :=
    if_neg (Int.not_lt.mpr (Int.le_of_lt (positive p)))
  rw [F]
  unfold RawExactDegree.row
  exact congrArg (fun cs => Row.mk cs (normalize p).den (normalize p).live)
    (compactUnique (coeff (normalize p).num))

#eval ([([3,-4,5,0,0] : List Int),[0,0,0]].map fun cs =>
  let q := prepare ⟨cs,-7,by decide⟩
  (q.num,q.den))
#print axioms positive
#print axioms sameRead
#print axioms sameZero
#print axioms sameAway
#print axioms compactUnique
#print axioms idem
end CoefficientPole.RawCompactNormalize2105
