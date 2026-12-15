import MasonSparseShape1520
set_option autoImplicit false
namespace CoefficientPole.StockSparsePadding
open StockSparseBasis (Entry compact)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)

def unitTail : Nat → List (List Int)
  | 0 => []
  | n+1 => [1]::unitTail n

def empty_slots (n : Nat) : (len : Nat) → Slots n len []
  | 0 => .done n
  | len+1 => .gap (empty_slots (n+1) len)

theorem pad_empty (n len : Nat) : pad n len []=unitTail len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => exact congrArg ([1]::·) (ih (n+1))

def widen {n len : Nat} {es : List Entry} (T : Slots n len es) (extra : Nat) :
    Slots n (len+extra) es :=
  match T with
  | .done n => by rw [Nat.zero_add]; exact empty_slots n extra
  | .gap A => by rw [Nat.succ_add]; exact .gap (widen A extra)
  | .fill E A => by rw [Nat.succ_add]; exact .fill E (widen A extra)

/-- Increasing an admissible span changes only an appended tail of
    canonical unit rows. Existing represented exponents do not move. -/
theorem pad_extend {n len : Nat} {es : List Entry} (T : Slots n len es) (extra : Nat) :
    pad n (len+extra) es = pad n len es ++ unitTail extra := by
  induction T with
  | done n => rw [Nat.zero_add,pad_empty]; rfl
  | gap T ih =>
    rw [Nat.succ_add,pad_gap (widen T extra),pad_gap T,ih]
    rfl
  | fill E T ih =>
    rw [Nat.succ_add,pad_fill,pad_fill,ih]
    rfl

theorem compact_emptyTail (n extra : Nat) : compact n (unitTail extra)=[] := by
  induction extra generalizing n with
  | zero => rfl
  | succ extra ih =>
    change compact n ([1]::unitTail extra)=[]
    rw [compact]
    exact ih (n+1)

/-- Erasure ignores a trailing unit padding layer even on arbitrary
    dense input, without requiring all of its existing rows canonical. -/
theorem compact_append_unit (n extra : Nat) (ps : List (List Int)) :
    compact n (ps++unitTail extra)=compact n ps := by
  induction ps generalizing n with
  | nil => exact compact_emptyTail n extra
  | cons p ps ih =>
    change compact n (p::(ps++unitTail extra))=compact n (p::ps)
    rw [compact,compact,ih]
 
theorem exact_prefix {p q : List (List Int)} (P : Each Compact p) (Q : Each Compact q)
    (n : Nat) (E : compact n p=compact n q) (h : p.length≤q.length) :
    q=p++unitTail (q.length-p.length) := by
  calc
    _ = pad n q.length (compact n q) := (restores_dense Q n).symm
    _ = pad n (p.length+(q.length-p.length)) (compact n p) := by rw [PairArithmetic.cut h,E]
    _ = pad n p.length (compact n p) ++ unitTail (q.length-p.length) :=
      pad_extend (compact_fits n p) _
    _ = _ := by rw [restores_dense P n]

/-- Same sparse representation if and only if the dense representations
    agree after adding only terminal units. Interior exponents remain
    fixed even when the originally declared spans differ. -/
theorem equals_iff_padded {p q : List (List Int)} (P : Each Compact p) (Q : Each Compact q) (n : Nat) :
    compact n p=compact n q ↔
    ∃ a b : Nat,p++unitTail a=q++unitTail b := by
  constructor
  · intro E
    cases Nat.le_total p.length q.length with
    | inl h => exact ⟨q.length-p.length,0,(exact_prefix P Q n E h).symm.trans (List.append_nil q).symm⟩
    | inr h => exact ⟨0,p.length-q.length,(List.append_nil p).trans (exact_prefix Q P n E.symm h)⟩
  · intro ⟨a,b,e⟩
    exact (compact_append_unit n a p).symm.trans
      ((congrArg (compact n) e).trans (compact_append_unit n b q))

theorem extended_fixture : pad 1 6 [(2,[0,1]),(4,[1,1])]=pad 1 4 [(2,[0,1]),(4,[1,1])]++unitTail 2 := by rfl

#print axioms widen
#print axioms pad_extend
#print axioms compact_append_unit
#print axioms exact_prefix
#print axioms equals_iff_padded
#print axioms extended_fixture
end CoefficientPole.StockSparsePadding

