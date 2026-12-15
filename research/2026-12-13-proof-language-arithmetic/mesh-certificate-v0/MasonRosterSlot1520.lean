import MasonIndependentRoster1515
import MasonCanonicalUnique1450
import MasonQuotientRestock1500
set_option autoImplicit false
namespace CoefficientPole.MasonRosterSlot
open StockPowerInventory (Roster)
open StockRosterPeel (peel)
open MasonIndependentRoster (Row radical compile)
open MasonNestedPairwise (Pairwise)
open ListDegree (coefficients)
open StockSquarefree (Squarefree)
open MasonStripScale (Rel)
open IntegerRowArithmetic (product_eval scale_eval eval_identifies)
open IntegerDegree (Degree)

/-- Forget the noncanonical arithmetic witness fields, retaining each
    input coefficient row and its exponent minus one. -/
def specs {p g r h : Row} : Roster p g r h → List (Row×Nat)
  | .nil => []
  | .cons f n _ _ t => (f,n)::specs t

def tick : List (Row×Nat) → List (Row×Nat)
  | [] => []
  | (_,0)::xs => tick xs
  | (f,n+1)::xs => (f,n)::tick xs

def label (n : Nat) : List Row → List (Row×Nat)
  | [] => []
  | f::fs => (f,n)::label (n+1) fs

theorem specs_peel {p g r h : Row} (T : Roster p g r h) :
    specs (peel T).roster = tick (specs T) := by
  induction T with
  | nil => rfl
  | cons f n F E T ih =>
    cases n with
    | zero => exact ih
    | succ n => exact congrArg ((f,n)::·) ih

theorem radical_specs {p g r h : Row} (T : Roster p g r h) :
    r = radical ((specs T).map Prod.fst) := by
  induction T with
  | nil => rfl
  | cons f n F E T ih =>
    change IntegerRowArithmetic.product f _ =
      IntegerRowArithmetic.product f (radical ((specs T).map Prod.fst))
    exact congrArg (IntegerRowArithmetic.product f) ih

theorem compiler_specs (n : Nat) {rows : List Row}
    (H : ∀ g,g∈rows → Squarefree g) (P : Pairwise rows) :
    specs (compile n rows H P) = label n rows := by
  induction P generalizing n with
  | nil => rfl
  | @cons f fs c t ih =>
    change (f,n)::specs (compile (n+1) fs (fun r e=>H r (.tail _ e)) t) =
      (f,n)::label (n+1) fs
    exact congrArg ((f,n)::·) (ih (n+1) (fun r e=>H r (.tail _ e)))

private theorem down_succ (n : Nat) (rows : List Row) :
    tick (label (n+1) rows) = label n rows := by
  induction rows generalizing n with
  | nil => rfl
  | cons f fs ih =>
    change (f,n)::tick (label ((n+1)+1) fs)=(f,n)::label (n+1) fs
    exact congrArg ((f,n)::·) (ih (n+1))

theorem drop_label (rows : List Row) : tick (label 0 rows) = label 0 rows.tail := by
  cases rows with
  | nil => rfl
  | cons f fs => exact down_succ 0 fs

private theorem originals (n : Nat) (rows : List Row) :
    (label n rows).map Prod.fst=rows := by
  induction rows generalizing n with
  | nil => rfl
  | cons f fs ih => exact congrArg (f::·) (ih (n+1))

/-- The first peel of any roster with these structural labels has
    exactly the suffix product, irrespective of how its stock proofs were made. -/
theorem peel_radical_suffix {p g r h : Row} {rows : List Row} (T : Roster p g r h)
    (s : specs T = label 0 rows) : (peel T).r'=radical rows.tail := by
  rw [radical_specs (peel T).roster,specs_peel,s,drop_label,originals]

def exact_slot (f : Row) (tail : List Row) :
    StockPolynomialPacking.Divides (radical tail) (radical (f::tail)) :=
  ⟨1,by decide,f,by
    apply eval_identifies
    intro x
    change IntegerSynthetic.eval x (IntegerRowArithmetic.scale 1 (IntegerRowArithmetic.product f (radical tail))) =
      IntegerSynthetic.eval x (IntegerRowArithmetic.product (radical tail) f)
    rw [scale_eval,Int.one_mul,product_eval,product_eval,PairArithmetic.timesComm]⟩

/-- Two consecutive matching radicals determine the intervening slot
    up to nonzero stock, with no assumption that slot is irreducible. -/
def factor_slot {f f' : Row} {tail tail' : List Row} {n : Nat}
    (upper : Rel (radical (f::tail)) (radical (f'::tail')))
    (lower : Rel (radical tail) (radical tail'))
    (d : Degree (coefficients (radical tail)) n) : Rel f f' :=
  StockQuotientRestock.relate lower upper (exact_slot f tail) (exact_slot f' tail') d

theorem normalized_slot {f f' : Row} {tail tail' : List Row} {n : Nat}
    (upper : Rel (radical (f::tail)) (radical (f'::tail')))
    (lower : Rel (radical tail) (radical tail'))
    (d : Degree (coefficients (radical tail)) n)
    (A : IntegerPseudoEuclid.Live f) (B : IntegerPseudoEuclid.Live f') :
    (MasonNormalizedBasis.canonicalRow f A).row = (MasonNormalizedBasis.canonicalRow f' B).row :=
  MasonCanonicalUnique.computed_unique A B (factor_slot upper lower d)

#print axioms specs_peel
#print axioms compiler_specs
#print axioms peel_radical_suffix
#print axioms factor_slot
#print axioms normalized_slot
end CoefficientPole.MasonRosterSlot
