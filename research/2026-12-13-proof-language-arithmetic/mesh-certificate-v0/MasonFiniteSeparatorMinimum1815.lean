import MasonDeletionSeparator1810
set_option autoImplicit false
namespace CoefficientPole.MasonFiniteSeparatorMinimum
open MasonFiniteLattice (Row)
open MasonCoefficientBooleanBridge (AtomModel coeffModel)
open MasonExpressionNF (Expr)
open MasonSeparatorVerifier (Payload check)
open MasonSparseSeparator (compact compress)
open MasonClausePrune (mapped_mem)

def sublists {a : Type} : List a→List (List a)
  | [] => [[]]
  | x::xs => let T := sublists xs; T ++ T.map (x::·)

theorem sublists_exact {a : Type} (X C : List a) :
    C∈sublists X ↔ C.Sublist X := by
  induction X generalizing C with
  | nil =>
    constructor
    · intro H
      cases H with
      | head => exact .slnil
      | tail _ H => cases H
    · intro H
      cases H
      exact .head _
  | cons x X ih =>
    change C∈sublists X++(sublists X).map (x::·) ↔ C.Sublist (x::X)
    constructor
    · intro H
      cases List.mem_append.mp H with
      | inl H => exact .cons x ((ih C).mp H)
      | inr H =>
        obtain ⟨Q,J,E⟩ := (mapped_mem (x::·) (sublists X) C).mp H
        rw [E]
        exact .cons₂ x ((ih Q).mp J)
    · intro H
      cases H with
      | cons _ H => exact List.mem_append.mpr (.inl ((ih _).mpr H))
      | cons₂ _ H =>
        exact List.mem_append.mpr (.inr ((mapped_mem _ _ _).mpr ⟨_,(ih _).mpr H,rfl⟩))

theorem sublists_count {a : Type} (X : List a) : (sublists X).length=2^X.length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    change (sublists X++(sublists X).map (x::·)).length=2^X.length.succ
    rw [List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

/-- A result certifies either absence of any admitted candidate or the
    best length found among the ENTIRE finite supplied candidate list. -/
inductive Search {a : Type} (accept : List a→Bool) (X : List (List a)) where
  | none : (∀ p,p∈X → accept p=false) → Search accept X
  | best (p : List a) : p∈X → accept p=true →
      (∀ q,q∈X → accept q=true → p.length≤q.length) → Search accept X

def search {a : Type} (accept : List a→Bool) : (X : List (List a)) → Search accept X
  | [] => .none (fun _ H=>by cases H)
  | p::ps =>
    match search accept ps with
    | .none no =>
      if H : accept p=true then
        .best p (.head _) H (fun _ I E=>by
          cases I with
          | head => exact Nat.le_refl _
          | tail _ I => cases (no _ I).symm.trans E)
      else
        .none (fun _ I=>by
          cases I with
          | head =>
            cases E : accept p with
            | false => rfl
            | true => exact False.elim (H E)
          | tail _ I => exact no _ I)
    | .best q J K best =>
      if H : accept p=true then
        if L : p.length≤q.length then
          .best p (.head _) H (fun _ I E=>by
            cases I with
            | head => exact Nat.le_refl _
            | tail _ I => exact Nat.le_trans L (best _ I E))
        else
          .best q (.tail _ J) K (fun _ I E=>by
            cases I with
            | head => exact Nat.le_of_lt (Nat.lt_of_not_ge L)
            | tail _ I => exact best _ I E)
      else
        .best q (.tail _ J) K (fun _ I E=>by
          cases I with
          | head => exact False.elim (H E)
          | tail _ I => exact best _ I E)

abbrev accept (M : AtomModel) (A B : Expr) (d : Bool) (rows : List Row) :=
  check M A B (d,rows)

structure Minimum (M : AtomModel) (A B : Expr) (d : Bool) (pool : List Row) where
  rows : List Row
  fromPool : rows.Sublist pool
  valid : accept M A B d rows=true
  minimal : ∀ q,q.Sublist pool → accept M A B d q=true → rows.length≤q.length

/-- Optimize accepted finite certificates, not arbitrary atom universes.
    The given support is already an admissible candidate, guaranteeing
    that a minimum is returned by finite exhaustive search. -/
def solve (M : AtomModel) (A B : Expr) (d : Bool) (pool : List Row)
    (H : accept M A B d pool=true) : Minimum M A B d pool :=
  match search (accept M A B d) (sublists pool) with
  | .none U => False.elim ((U _ ((sublists_exact pool pool).mpr (List.Sublist.refl pool))).symm.trans H |> Bool.noConfusion)
  | .best q I E U =>
    ⟨q,(sublists_exact _ _).mp I,E,fun z J F=>U z ((sublists_exact _ _).mpr J) F⟩

def compactMinimum (M : AtomModel) (A B : Expr) (p : Payload) (H : check M A B p=true) :
    Minimum M A B p.1 (compact M p.2) :=
  solve M A B p.1 (compact M p.2) ((MasonSparseSeparator.check_exact M A B p).trans H)

/-- No strictly shorter sublist of the computed answer can separate in
    the same direction. Same-length sublists must be the literal lookup. -/
theorem strict_sublist_rejected {M : AtomModel} {A B : Expr} {d : Bool} {pool : List Row}
    (S : Minimum M A B d pool) (q : List Row) (Q : q.Sublist S.rows)
    (N : q≠S.rows) : accept M A B d q=false := by
  cases E : accept M A B d q with
  | false => rfl
  | true => exact False.elim (N (List.Sublist.eq_of_length_le Q (S.minimal q (Q.trans S.fromPool) E)))

theorem fixture :
    (compactMinimum coeffModel (.atom [1,1]) .bottom (true,[[1,1],[2]]) rfl).rows=[[1,1]] :=
  rfl

#print axioms sublists_exact
#print axioms sublists_count
#print axioms search
#print axioms solve
#print axioms compactMinimum
#print axioms strict_sublist_rejected
#print axioms fixture
end CoefficientPole.MasonFiniteSeparatorMinimum
