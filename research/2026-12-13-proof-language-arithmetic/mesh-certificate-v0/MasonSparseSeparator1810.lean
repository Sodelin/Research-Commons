import MasonSeparatorVerifier1805
set_option autoImplicit false
namespace CoefficientPole.MasonSparseSeparator
open MasonFiniteLattice (Row)
open MasonCoefficientBooleanBridge (AtomModel Respects)
open MasonClausePrune (hit hit_witness)
open MasonAntichain (select cull Separated hit_of_member)
open MasonClassOrder (Covers EqClass)
open MasonComputedSeparator (Verdict audit witness)
open MasonBooleanExpression1750 (run)
open MasonExpressionNF (Expr)
open MasonSeparatorVerifier (Payload check)

def compact (M : AtomModel) (xs : List Row) : List Row := select M.key xs

theorem subset (M : AtomModel) (xs : List Row) :
    ∀ x,x∈compact M xs → x∈xs :=
  MasonAntichain.subset _ _

theorem separated (M : AtomModel) (xs : List Row) :
    (compact M xs).Pairwise (Separated M.key) := MasonAntichain.antichain _ _

theorem cull_length {a : Type} (drop : a→a→Bool) (p : a) (xs : List a) :
    (cull drop p xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    cases E : drop q p with
    | false =>
      rw [cull,E]
      exact Nat.succ_le_succ ih
    | true =>
      rw [cull,E]
      exact Nat.le_trans ih (Nat.le_succ _)

theorem select_length {a : Type} (drop : a→a→Bool) (xs : List a) :
    (select drop xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases E : hit drop x (select drop xs) with
    | false =>
      rw [select,E]
      exact Nat.succ_le_succ (Nat.le_trans (cull_length drop x (select drop xs)) ih)
    | true =>
      rw [select,E]
      exact Nat.le_trans ih (Nat.le_succ _)

theorem length_bound (M : AtomModel) (xs : List Row) :
    (compact M xs).length≤xs.length := select_length _ _

private theorem bool_eq {a b : Bool} (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

/-- Removing alias copies leaves the entire valuation unchanged, including
    atoms never mentioned by either of the two expressions. -/
theorem witness_exact (M : AtomModel) (xs : List Row) (p : Row) :
    MasonComputedSeparator.witness M (compact M xs) p=MasonComputedSeparator.witness M xs p := by
  apply bool_eq
  constructor
  · intro H
    obtain ⟨q,I,E⟩ := hit_witness M.key p (compact M xs) H
    exact hit_of_member M.key p q xs E (subset M xs q I)
  · intro H
    obtain ⟨q,I,E⟩ := hit_witness M.key p xs H
    obtain ⟨r,J,F⟩ := MasonAntichain.cover M.key (fun x y=>M.transitive x y) xs q I
    cases F with
    | inl T => exact hit_of_member M.key p r (compact M xs) (T ▸ E) J
    | inr T => exact hit_of_member M.key p r (compact M xs) (M.transitive E T) J

/-- Every true atom has one and only one listed representative of its
    class, and false atoms have none. Hence the length bound counts
    distinct classes, rather than a quantity padded by duplicates. -/
theorem true_unique (M : AtomModel) (xs : List Row) (p : Row) :
    MasonComputedSeparator.witness M xs p=true ↔
      ∃ q,q∈compact M xs ∧ M.key p q=true ∧
        ∀ r,r∈compact M xs → M.key p r=true → q=r := by
  constructor
  · intro H
    have V := (witness_exact M xs p).trans H
    obtain ⟨q,I,E⟩ := hit_witness M.key p (compact M xs) V
    exact ⟨q,I,E,fun r J F=>
      MasonMaximalClasses.representative_unique M.key (fun x y=>M.transitive x y) xs I J (M.symm E) F⟩
  · intro ⟨q,I,E,_⟩
    exact (witness_exact M xs p).symm.trans (hit_of_member M.key p q (compact M xs) E I)

/-- Two alternative finite listings of the same true atom classes compress
    to the same classes, not necessarily the same chosen raw spellings. -/
theorem canonical (M : AtomModel) {xs ys : List Row}
    (L : Covers M.key xs ys) (R : Covers M.key ys xs) :
    Covers M.key (compact M xs) (compact M ys) ∧ Covers M.key (compact M ys) (compact M xs) :=
  MasonClassOrder.selected_iff M.key (fun x y=>M.transitive x y) M.refl L R

theorem run_recode {u v : Row→Bool} (H : ∀ p,u p=v p) (A : Expr) :
    run u A=run v A := by
  induction A with
  | atom p => exact H p
  | bottom => rfl
  | top => rfl
  | meet A B a b =>
    change (run u A && run u B)=(run v A && run v B)
    rw [a,b]
  | join A B a b =>
    change (run u A || run u B)=(run v A || run v B)
    rw [a,b]

def compress (M : AtomModel) (p : Payload) : Payload :=
  (p.1,compact M p.2)

theorem check_exact (M : AtomModel) (A B : Expr) (p : Payload) :
    check M A B (compress M p)=check M A B p := by
  have U := run_recode (witness_exact M p.2) A
  have V := run_recode (witness_exact M p.2) B
  unfold check
  change (if p.1 then run (MasonComputedSeparator.witness M (compact M p.2)) A &&
      !(run (MasonComputedSeparator.witness M (compact M p.2)) B) else
      !(run (MasonComputedSeparator.witness M (compact M p.2)) A) &&
      run (MasonComputedSeparator.witness M (compact M p.2)) B)=_
  rw [U,V]

def sparsePayload (M : AtomModel) (A B : Expr) : Option Payload :=
  (audit M A B).payload.map (compress M)

theorem sparse_checked (M : AtomModel) (A B : Expr) {p : Payload}
    (H : (audit M A B).payload=some p) :
    sparsePayload M A B=some (compress M p) ∧
      check M A B (compress M p)=true ∧
      (compress M p).2.length≤p.2.length ∧ (compress M p).2.Pairwise (Separated M.key) := by
  have V := MasonSeparatorVerifier.verdict_accepts (audit M A B) H
  exact ⟨by unfold sparsePayload; rw [H]; rfl,
    (check_exact M A B p).trans V,length_bound M p.2,separated M p.2⟩

theorem fixture :
    compact MasonCoefficientBooleanBridge.associateModel [[4,4],[-4,-4,0],[4,4,0,0]]=[[4,4,0,0]] ∧
    compact MasonCoefficientBooleanBridge.coeffModel [[4,4],[-4,-4,0],[4,4,0,0]]=[[-4,-4,0],[4,4,0,0]] :=
  ⟨rfl,rfl⟩

#print axioms length_bound
#print axioms witness_exact
#print axioms true_unique
#print axioms canonical
#print axioms check_exact
#print axioms sparse_checked
#print axioms fixture
end CoefficientPole.MasonSparseSeparator
