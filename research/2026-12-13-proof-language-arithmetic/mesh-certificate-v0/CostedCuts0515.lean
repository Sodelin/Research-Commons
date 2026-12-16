import RemovalOrder0511
set_option autoImplicit false
open FinitePremiseCertificate0505
universe u
namespace CostedCuts
variable {A : Type u}
def cost (w : A → Nat) : List A → Nat
  | [] => 0
  | x :: xs => w x + cost w xs
def hit (K : A → Prop) (xs : List A) := ∃ a, a ∈ xs ∧ K a

theorem hitOfExclusion {R : List A → A → Prop} {C K : A → Prop} {xs : List A} {z : A}
    (split : ∀ a, C a ∨ K a)
    (close : ∀ p a, R p a → (∀ y, y ∈ p → C y) → C a)
    (miss : ¬ C z) (success : Derives (fun a => a ∈ xs) R z) : hit K xs := by
  have scan : ∀ s : List A, (∀ j, j ∈ s → C j) ∨ hit K s := by
    intro s
    induction s with
    | nil => exact .inl (fun _ h => nomatch h)
    | cons a s ih =>
      cases split a with
      | inr ha => exact .inr ⟨a,.head _,ha⟩
      | inl ha =>
        cases ih with
        | inr h =>
          obtain ⟨b,hb,kb⟩ := h
          exact .inr ⟨b,.tail _ hb,kb⟩
        | inl h =>
          apply Or.inl
          intro y m
          cases m with
          | head => exact ha
          | tail _ rest => exact h _ rest
  exact (scan xs).elim (fun all => False.elim (miss (sound ⟨all,close⟩ success))) id

theorem peel (w : A → Nat) {a : A} {xs : List A} (has : a ∈ xs) :
    ∃ ys, cost w xs = w a + cost w ys ∧ (∀ b, b ∈ xs → b = a ∨ b ∈ ys) := by
  induction has with
  | head xs =>
    refine ⟨xs,rfl,?_⟩
    intro b m
    cases m with
    | head => exact .inl rfl
    | tail _ m => exact .inr m
  | tail c _ ih =>
    obtain ⟨ys,eq,keep⟩ := ih
    refine ⟨c :: ys,?_,?_⟩
    · exact Eq.trans (congrArg (fun n => w c + n) eq) (Nat.add_left_comm (w c) (w a) _)
    · intro b m
      cases m with
      | head => exact .inr (.head _)
      | tail _ rest =>
        exact (keep _ rest).elim Or.inl (fun h => .inr (.tail _ h))

structure Cut (A : Type u) where
  predicate : A → Prop
  charge : Nat

def lower : List (Cut A) → Nat
  | [] => 0
  | c :: cs => c.charge + lower cs

theorem lowerBound (w : A → Nat) {cuts : List (Cut A)} {xs : List A}
    (valid : ∀ c, c ∈ cuts → ∀ a, c.predicate a → c.charge ≤ w a)
    (sep : cuts.Pairwise (fun c d => ∀ x, c.predicate x → d.predicate x → False))
    (allHit : ∀ c, c ∈ cuts → hit c.predicate xs) : lower cuts ≤ cost w xs := by
  induction cuts generalizing xs with
  | nil => exact Nat.zero_le _
  | cons c cs IH =>
    cases sep with
    | cons different tailSep =>
      obtain ⟨a,mem,pa⟩ := allHit c (.head _)
      obtain ⟨ys,eq,keep⟩ := peel w mem
      have tailHit : ∀ d, d ∈ cs → hit d.predicate ys := by
        intro d md
        obtain ⟨b,mb,pb⟩ := allHit d (.tail _ md)
        cases keep b mb with
        | inr mb' => exact ⟨b,mb',pb⟩
        | inl he =>
          cases he
          exact False.elim (different d md a pa pb)
      have tailBound := IH (fun d md => valid d (.tail _ md)) tailSep tailHit
      have headBound := valid c (.head _) a pa
      rw [eq]
      exact Nat.add_le_add headBound tailBound

/-- "No countermodel" does not by itself produce a positive proof constructively. -/
theorem noCountermodelIffNN {S : A → Prop} {R : List A → A → Prop} {z : A} :
    (¬ ∃ C, Closed S R C ∧ ¬ C z) ↔ ¬ ¬ Derives S R z :=
  ⟨fun h nd => h ⟨Derives S R, derivesClosed S R, nd⟩,
   fun nn ⟨_, h, no⟩ => nn (fun d => no (sound h d))⟩
#print axioms noCountermodelIffNN
#print axioms peel
#print axioms hitOfExclusion
#print axioms lowerBound
end CostedCuts
namespace CostedCuts.StarFixture
open RemovalOrder0511.Star
def roster : List (Option Bool) := [some false,some true]
def weight (hc : Nat) : Option Bool → Nat
  | none => hc
  | some _ => 1
def leaf (b : Bool) : Cut (Option Bool) := ⟨fun a => a = some b,1⟩
theorem oneLower {A : Type u} (w : A → Nat) {a : A} {xs : List A} (mem : a ∈ xs) :
    w a ≤ cost w xs := by
  obtain ⟨_,eq,_⟩ := peel w mem
  rw [eq]
  exact Nat.le_add_right _ _
def hubDecision : (xs : List (Option Bool)) → Decidable (none ∈ xs)
  | [] => .isFalse (fun h => nomatch h)
  | none :: xs => .isTrue (.head xs)
  | some b :: xs =>
    match hubDecision xs with
    | .isTrue h => .isTrue (.tail (some b) h)
    | .isFalse h => .isFalse (fun m => match m with | .tail _ rest => h rest)
def optimum (hc : Nat) : Nat := if 2 ≤ hc then 2 else hc
theorem optHub (hc : Nat) : optimum hc ≤ hc := by
  cases (inferInstance : Decidable (2 ≤ hc)) with
  | isTrue h => rw [optimum,if_pos h]; exact h
  | isFalse h => rw [optimum,if_neg h]; exact Nat.le_refl _
theorem optLeaves (hc : Nat) : optimum hc ≤ 2 := by
  cases (inferInstance : Decidable (2 ≤ hc)) with
  | isTrue h => rw [optimum,if_pos h]; exact Nat.le_refl _
  | isFalse h => rw [optimum,if_neg h]; exact Nat.le_of_not_ge h
theorem exactCost (hc : Nat) :
    (∀ xs : List (Option Bool), Enough roster (fun x => x ∈ xs) →
      optimum hc ≤ cost (weight hc) xs) ∧
    ∃ xs : List (Option Bool), Enough roster (fun x => x ∈ xs) ∧
      cost (weight hc) xs = optimum hc := by
  have cover : ∀ b : Bool, some b ∈ roster := by
    intro b
    cases b
    · exact .head _
    · exact .tail _ (.head _)
  have only : ∀ a, a ∈ roster → ∃ b, a = some b :=
    onTwo (C := fun a => ∃ b, a = some b) ⟨false,rfl⟩ ⟨true,rfl⟩
  constructor
  · intro xs h
    have dec := hubDecision xs
    cases dec with
    | isTrue hn => exact Nat.le_trans (optHub hc) (oneLower (weight hc) hn)
    | isFalse hn =>
      have both := trapped cover hn h
      have v : ∀ c, c ∈ [leaf false,leaf true] →
          ∀ a, c.predicate a → c.charge ≤ weight hc a :=
        onTwo (C := fun (c : Cut (Option Bool)) => ∀ a, c.predicate a → c.charge ≤ weight hc a)
          (fun _ e => e.symm ▸ Nat.le_refl 1) (fun _ e => e.symm ▸ Nat.le_refl 1)
      have p : [leaf false,leaf true].Pairwise
          (fun c d => ∀ a, c.predicate a → d.predicate a → False) := by
        constructor
        · intro d md
          cases md with
          | head => intro a ha hb; exact (nomatch ha.symm.trans hb)
          | tail _ e => exact (nomatch e)
        · constructor
          · intro d md; exact (nomatch md)
          · constructor
      have h2 : ∀ c, c ∈ [leaf false,leaf true] → hit c.predicate xs :=
        onTwo (C := fun (c : Cut (Option Bool)) => hit c.predicate xs)
          ⟨some false,both false,rfl⟩ ⟨some true,both true,rfl⟩
      exact Nat.le_trans (optLeaves hc) (lowerBound (weight hc) v p h2)
  · cases (inferInstance : Decidable (2 ≤ hc)) with
    | isTrue l => exact ⟨roster,leaves only cover,(if_pos l).symm⟩
    | isFalse l => exact ⟨[none],hub (.head []),(if_neg l).symm⟩

/-- Direct optimizer, not an enumeration of the power set. -/
def select (hc : Nat) : List (Option Bool) := if 2 ≤ hc then roster else [none]
theorem selectionCertificate (hc : Nat) :
    Enough roster (fun a => a ∈ select hc) ∧ cost (weight hc) (select hc) = optimum hc := by
  have cover : ∀ b : Bool, some b ∈ roster := by
    intro b
    cases b
    · exact .head _
    · exact .tail _ (.head _)
  have only : ∀ a, a ∈ roster → ∃ b, a = some b :=
    onTwo (C := fun a => ∃ b, a = some b) ⟨false,rfl⟩ ⟨true,rfl⟩
  cases (inferInstance : Decidable (2 ≤ hc)) with
  | isTrue l =>
    refine ⟨?_,?_⟩
    · rw [select,if_pos l]; exact leaves only cover
    · rw [select,if_pos l,optimum,if_pos l]; rfl
  | isFalse l =>
    refine ⟨?_,?_⟩
    · rw [select,if_neg l]; exact hub (.head [])
    · rw [select,if_neg l,optimum,if_neg l]; rfl
#print axioms exactCost
#print axioms selectionCertificate
end CostedCuts.StarFixture

