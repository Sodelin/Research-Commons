import BinaryFamily.Binary

namespace ClockTower
open FamilyBinary

def low : Bin → Bool
  | .zero => false
  | .pos .one => true
  | .pos (.even _) => false
  | .pos (.odd _) => true

def rest : Bin → Bin
  | .zero | .pos .one => .zero
  | .pos (.even high) | .pos (.odd high) => .pos high

def restore : Bool → Bin → Bin
  | false,.zero => .zero
  | true,.zero => .pos .one
  | false,.pos h => .pos (.even h)
  | true,.pos h => .pos (.odd h)

theorem restore_views (b : Bin) : restore (low b) (rest b) = b := by
  cases b with
  | zero => rfl
  | pos p => cases p <;> rfl

/-- A requested depth is a row of switches, not a numeric modulus. -/
def observe : List Unit → Bin → List Bool
  | [],_ => []
  | _::plan,b => low b :: observe plan (rest b)

/-- An actual finite ripple clock; its length is unchanged and final
    carry is discarded. No exponent or numerical order is used. -/
def tick : List Bool → List Bool
  | [] => []
  | false::tail => true::tail
  | true::tail => false::tick tail

theorem observes_step (plan : List Unit) (b : Bin) :
    observe plan b.inc = tick (observe plan b) := by
  induction plan generalizing b with
  | nil => rfl
  | cons u plan ih =>
    cases b with
    | zero => rfl
    | pos p =>
      cases p with
      | one =>
        change false :: observe plan (.pos .one) = false :: tick (observe plan .zero)
        rw [← ih .zero]
        rfl
      | even p => rfl
      | odd p =>
        change false :: observe plan (.pos p.inc) = false :: tick (observe plan (.pos p))
        rw [← ih (.pos p)]
        rfl

def hiddenAfter : List Unit → Pos
  | [] => .one
  | _::plan => .even (hiddenAfter plan)

theorem fixed_depth_alias (plan : List Unit) :
    observe plan .zero = observe plan (.pos (hiddenAfter plan)) := by
  induction plan with
  | nil => rfl
  | cons u plan ih =>
    change false :: observe plan .zero = false :: observe plan (.pos (hiddenAfter plan))
    rw [ih]

theorem next_depth_breaks_alias (plan : List Unit) :
    observe (()::plan) .zero ≠ observe (()::plan) (.pos (hiddenAfter plan)) := by
  induction plan with
  | nil => decide
  | cons u plan ih =>
    intro h
    change false :: observe (()::plan) .zero =
      false :: observe (()::plan) (.pos (hiddenAfter plan)) at h
    exact ih (List.cons.inj h).2

/-- A structural resource bound for the correctness proof only. -/
def pdepth : Pos → Nat
  | .one => 1
  | .even p | .odd p => pdepth p+1

def depth : Bin → Nat
  | .zero => 0
  | .pos p => pdepth p

theorem depth_zero (b : Bin) (h : depth b ≤ 0) : b = .zero := by
  cases b with
  | zero => rfl
  | pos p => cases p <;> simp [depth,pdepth] at h

theorem rest_budget (b : Bin) (k : Nat) (h : depth b ≤ k+1) : depth (rest b) ≤ k := by
  cases b with
  | zero => exact Nat.zero_le _
  | pos p =>
    cases p <;> simp [depth,pdepth,rest] at * <;> omega

/-- Quantitative pair-specific recovery. Proof uses recursion on the
    observation budget, not an axiom about arbitrary carrier states. -/
theorem budget_recovers (k : Nat) (a b : Bin) (ha : depth a≤k) (hb : depth b≤k)
    (equal : observe (List.replicate k ()) a = observe (List.replicate k ()) b) : a=b := by
  induction k generalizing a b with
  | zero => exact (depth_zero a ha).trans (depth_zero b hb).symm
  | succ k ih =>
    change low a :: observe (List.replicate k ()) (rest a) =
      low b :: observe (List.replicate k ()) (rest b) at equal
    obtain ⟨hLow,hTail⟩ := List.cons.inj equal
    have hRest := ih (rest a) (rest b) (rest_budget a k ha) (rest_budget b k hb) hTail
    calc
      a = restore (low a) (rest a) := (restore_views a).symm
      _ = restore (low b) (rest b) := by rw [hLow,hRest]
      _ = b := restore_views b

theorem clocks_jointly_faithful (a b : Bin)
    (all : ∀ plan, observe plan a = observe plan b) : a=b :=
  budget_recovers (max (depth a) (depth b)) a b (Nat.le_max_left _ _) (Nat.le_max_right _ _) (all _)


/-- Exhaustion evidence built only from the requested observation plan.
    No natural-number budget appears in this judgment. -/
inductive Exhausts : List Unit → Bin → Prop where
  | empty : Exhausts [] .zero
  | more : Exhausts plan (rest b) → Exhausts (()::plan) b

theorem zero_exhausts (plan : List Unit) : Exhausts plan .zero := by
  induction plan with
  | nil => exact .empty
  | cons u plan ih =>
    cases u
    exact .more ih

def posPlan : Pos → List Unit
  | .one => [()]
  | .even p | .odd p => () :: posPlan p

def sufficientPlan : Bin → List Unit
  | .zero => []
  | .pos p => posPlan p

theorem pos_exhausts (p : Pos) : Exhausts (posPlan p) (.pos p) := by
  induction p with
  | one => exact .more .empty
  | even p ih => exact .more ih
  | odd p ih => exact .more ih

theorem plan_exhausts (b : Bin) : Exhausts (sufficientPlan b) b :=
  match b with
  | .zero => .empty
  | .pos p => pos_exhausts p

theorem extend_plan {plan : List Unit} {b : Bin} (h : Exhausts plan b)
    (extra : List Unit) : Exhausts (plan ++ extra) b := by
  induction h with
  | empty => exact zero_exhausts extra
  | more h ih => exact .more ih

theorem rest_exhausts {plan : List Unit} {b : Bin} (h : Exhausts plan b) :
    Exhausts plan (rest b) := by
  induction h with
  | empty => exact .empty
  | more h ih => exact .more ih

theorem prepend_plan {plan : List Unit} {b : Bin} (h : Exhausts plan b)
    (extra : List Unit) : Exhausts (extra ++ plan) b := by
  induction extra generalizing b with
  | nil => exact h
  | cons u extra ih =>
    cases u
    exact .more (ih (rest_exhausts h))

theorem recover_without_count (plan : List Unit) (a b : Bin)
    (ha : Exhausts plan a) (hb : Exhausts plan b)
    (same : observe plan a = observe plan b) : a=b := by
  induction plan generalizing a b with
  | nil => cases ha; cases hb; rfl
  | cons u plan ih =>
    cases u
    cases ha with
    | more aTail =>
      cases hb with
      | more bTail =>
        have ⟨sameLow,sameTail⟩ := List.cons.inj same
        have sameRest := ih (rest a) (rest b) aTail bTail sameTail
        calc
          a = restore (low a) (rest a) := (restore_views a).symm
          _ = restore (low b) (rest b) := by rw [sameLow,sameRest]
          _ = b := restore_views b

theorem all_clocks_suffice_without_count (a b : Bin)
    (all : ∀ plan, observe plan a=observe plan b) : a=b :=
  let plan := sufficientPlan a ++ sufficientPlan b
  recover_without_count plan a b
    (extend_plan (plan_exhausts a) (sufficientPlan b))
    (prepend_plan (plan_exhausts b) (sufficientPlan a))
    (all plan)

#print axioms recover_without_count
#print axioms all_clocks_suffice_without_count

#print axioms observes_step
#print axioms fixed_depth_alias
#print axioms next_depth_breaks_alias
#print axioms budget_recovers
#print axioms clocks_jointly_faithful
end ClockTower
