import MasonSparseBasis1515
set_option autoImplicit false
namespace CoefficientPole.StockSparsePadding
open StockSparseBasis (Entry compact constant_unit)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open ListDegree (lastDegree last_exact)

def pad (n : Nat) : Nat → List Entry → List (List Int)
  | 0,_ => []
  | fuel+1,[] => [1]::pad (n+1) fuel []
  | fuel+1,(k,p)::more =>
    if k=n then p::pad (n+1) fuel more
    else [1]::pad (n+1) fuel ((k,p)::more)

/-- Validity is exactly ordered, distinct in-range positions and
    positive-degree occupied rows. Every gap is a canonical unit. -/
inductive Slots : Nat → Nat → List Entry → Type where
  | done (n : Nat) : Slots n 0 []
  | gap {n fuel : Nat} {es : List Entry} (T : Slots (n+1) fuel es) :
      Slots n (fuel+1) es
  | fill {n fuel j : Nat} {p : List Int} {es : List Entry}
      (live : lastDegree p=some (j+1)) (T : Slots (n+1) fuel es) :
      Slots n (fuel+1) ((n,p)::es)

theorem first_at_least {n fuel : Nat} {es : List Entry} (T : Slots n fuel es) :
    ∀ e,e∈es → n≤e.1 := by
  induction T with
  | done => intro e h; cases h
  | gap _ ih =>
    intro e h
    exact Nat.le_trans (Nat.le_succ _) (ih e h)
  | fill _ _ ih =>
    intro e h
    cases h with
    | head => exact Nat.le_refl _
    | tail _ h => exact Nat.le_trans (Nat.le_succ _) (ih e h)

theorem pad_gap {n fuel : Nat} {es : List Entry} (T : Slots (n+1) fuel es) :
    pad n (fuel+1) es=[1]::pad (n+1) fuel es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨k,p⟩ := e
    have b : n+1≤k := first_at_least T (k,p) (.head _)
    have ne : k≠n := fun z=>Nat.not_succ_le_self n (z ▸ b)
    rw [pad,if_neg ne]

theorem pad_fill (n fuel : Nat) (p : List Int) (es : List Entry) :
    pad n (fuel+1) ((n,p)::es)=p::pad (n+1) fuel es := by
  rw [pad,if_pos rfl]

theorem erases_padding {n fuel : Nat} {es : List Entry} (T : Slots n fuel es) :
    compact n (pad n fuel es)=es := by
  induction T with
  | done => rfl
  | gap T ih =>
    rw [pad_gap T,compact]
    exact ih
  | fill live _ ih =>
    rw [pad_fill,compact,live,ih]

/-- Every erased list already fits its original position interval,
    including those lists whose discarded entries fail normalization. -/
def compact_fits (n : Nat) (ps : List (List Int)) : Slots n ps.length (compact n ps) :=
  match ps with
  | [] => .done n
  | p::ps => by
    have T := compact_fits (n+1) ps
    unfold compact
    cases h : lastDegree p with
    | none => exact .gap T
    | some d =>
      cases d with
      | zero => exact .gap T
      | succ d => exact .fill h T

/-- Supplying the original span is essential: unit padding at the end
    is then restored exactly, including the all-unit case. -/
theorem restores_dense {ps : List (List Int)} (C : Each Compact ps) (n : Nat) :
    pad n ps.length (compact n ps)=ps := by
  induction C generalizing n with
  | nil => rfl
  | @cons p ps Q T ih =>
    have E := (last_exact p _).mpr Q.exact
    cases e : Q.degree with
    | zero =>
      rw [e] at E
      have ec : compact n (p::ps)=compact (n+1) ps := by rw [compact,E]
      change pad n (ps.length+1) (compact n (p::ps))=p::ps
      rw [ec,pad_gap (compact_fits (n+1) ps),ih,constant_unit Q e]
    | succ j =>
      rw [e] at E
      have ec : compact n (p::ps)=(n,p)::compact (n+1) ps := by rw [compact,E]
      change pad n (ps.length+1) (compact n (p::ps))=p::ps
      rw [ec,pad_fill,ih]

theorem erasure_idempotent (n fuel : Nat) (ps : List (List Int)) (h : fuel=ps.length) :
    compact n (pad n fuel (compact n ps))=compact n ps :=
  h.symm ▸ erases_padding (compact_fits n ps)

theorem fixture :
    pad 1 5 [(2,[1,1]),(4,[0,1])]=[[1],[1,1],[1],[0,1],[1]] := by rfl

#print axioms erases_padding
#print axioms compact_fits
#print axioms restores_dense
#print axioms erasure_idempotent
#print axioms fixture
end CoefficientPole.StockSparsePadding

