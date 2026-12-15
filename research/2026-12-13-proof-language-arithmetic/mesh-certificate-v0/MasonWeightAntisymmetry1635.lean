import MasonTraceDivisibility1630
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedDivisibility
open MasonOuterWeights (Weights view)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open ListDegree (coefficients)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open StockPolynomialPacking (Divides)

/-- The neutral row carries no multiplicity information. All other slots do. -/
inductive SameVisible : {rs : List (List Int)} → Weights rs → Weights rs → Prop where
  | nil : SameVisible .nil .nil
  | cons {p : List Int} {rs : List (List Int)} {m n : Nat} {A B : Weights rs}
      (head : p = [1] ∨ m = n) (tail : SameVisible A B) :
      SameVisible (Weights.cons (p:=p) m A) (.cons n B)

theorem mutual_visible {rs : List (List Int)} {A B : Weights rs} :
    WeakLe A B → WeakLe B A → SameVisible A B := by
  intro e
  induction e with
  | nil => intro _; exact .nil
  | cons h t ih =>
    intro e
    cases e with
    | cons g u =>
      apply SameVisible.cons _ (ih u)
      cases h with
      | inl h => exact .inl h
      | inr h =>
        cases g with
        | inl g => exact .inl g
        | inr g => exact .inr (Nat.le_antisymm h g)

theorem visible_mutual {rs : List (List Int)} {A B : Weights rs} :
    SameVisible A B → WeakLe A B ∧ WeakLe B A := by
  intro e
  induction e with
  | nil => exact ⟨.nil,.nil⟩
  | cons h _ ih =>
    cases h with
    | inl h => exact ⟨.cons (.inl h) ih.1,.cons (.inl h) ih.2⟩
    | inr h => exact h ▸ ⟨.cons (.inr (Nat.le_refl _)) ih.1,.cons (.inr (Nat.le_refl _)) ih.2⟩

theorem visible_evaluation {rs : List (List Int)} {A B : Weights rs} (H : SameVisible A B) (x : Int) :
    view A x = view B x := by
  induction H with
  | nil => rfl
  | @cons p rs m n A B h t ih =>
    change eval x (product (power p m) (powered A)) = eval x (product (power p n) (powered B))
    rw [product_eval, product_eval]
    change eval x (powered A) = eval x (powered B) at ih
    rw [ih]
    cases h with
    | inr h => rw [h]
    | inl h =>
      rw [h]
      have e (k : Nat) : eval x (power [1] k) = 1 := by
        have E : eval x [1] = 1 := by change 1+x*0=1; rw [Int.mul_zero,Int.add_zero]
        induction k with
        | zero => exact E
        | succ k hk =>
          change eval x (product [1] (power [1] k)) = 1
          rw [product_eval, E, hk, Int.one_mul]
      rw [e,e]

theorem stocked_mutual_iff_visible {rs : List (List Int)} (D : Each Compact rs)
    (C : Pairwise rs) (A B : Weights rs) :
    (Nonempty (Divides (powered A) (powered B)) ∧ Nonempty (Divides (powered B) (powered A))) ↔
      SameVisible A B := by
  constructor
  · intro ⟨⟨h⟩,⟨g⟩⟩
    exact mutual_visible (weak_only_if D C A B h) (weak_only_if D C B A g)
  · intro h
    have e := visible_mutual h
    exact ⟨⟨weak_divides e.1⟩,⟨weak_divides e.2⟩⟩

theorem stocked_mutual_coefficients {rs : List (List Int)} (D : Each Compact rs)
    (C : Pairwise rs) (A B : Weights rs) (H : Divides (powered A) (powered B))
    (G : Divides (powered B) (powered A)) (k : Nat) :
    coefficients (powered A) k = coefficients (powered B) k := by
  exact eval_identifies _ _ (visible_evaluation (mutual_visible (weak_only_if D C A B H)
    (weak_only_if D C B A G))) k

#print axioms mutual_visible
#print axioms visible_mutual
#print axioms visible_evaluation
#print axioms stocked_mutual_iff_visible
#print axioms stocked_mutual_coefficients
end CoefficientPole.MasonWeightedDivisibility
