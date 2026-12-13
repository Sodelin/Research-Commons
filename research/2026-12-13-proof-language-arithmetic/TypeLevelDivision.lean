import Init

namespace FreeProofAction

/-- Atomic normal proof bodies in the context x:A, f:A→A.
    The permitted heads are x and one application of f to a body. -/
inductive Body where
  | x : Body
  | app (t : Body) : Body

def interpret {A : Type} (f : A → A) (v : A) : Body → A
  | .x => v
  | .app t => f (interpret f v t)

def splice : Body → Body → Body
  | .x, v => v
  | .app u, v => .app (splice u v)

def substituteArrow : Body → Body → Body
  | .x, _ => .x
  | .app u, v => splice v (substituteArrow u v)

theorem interpret_splice {A : Type} (f : A → A) (x : A) (u v : Body) :
    interpret f x (splice u v) = interpret f (interpret f x v) u := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg f ih

theorem interpret_substitute {A : Type} (f : A → A) (x : A) (u v : Body) :
    interpret f x (substituteArrow u v) =
    interpret (fun y => interpret f y v) x u := by
  induction u with
  | x => rfl
  | app t ih =>
    change interpret f x (splice v (substituteArrow t v)) =
      interpret f (interpret (fun y => interpret f y v) x t) v
    rw [interpret_splice,ih]

theorem self_interpret (u : Body) : interpret Body.app Body.x u = u := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg Body.app ih

theorem observe_iff_equal (u v : Body) :
    (∀ (A : Type) (f : A → A) (x : A), interpret f x u = interpret f x v) ↔ u=v := by
  constructor
  · intro h
    have hh := h Body Body.app Body.x
    rw [self_interpret,self_interpret] at hh
    exact hh
  · intro h
    subst v
    intro A f x
    rfl

theorem splice_assoc (u v w : Body) : splice (splice u v) w = splice u (splice v w) := by
  induction u with
  | x => rfl
  | app t ih => exact congrArg Body.app ih

theorem interpret_congr {A : Type} {f g : A → A} (h : ∀ y, f y=g y)
    (x : A) (u : Body) : interpret f x u=interpret g x u := by
  induction u with
  | x => rfl
  | app t ih =>
    change f (interpret f x t) = g (interpret g x t)
    rw [ih,h]

theorem substitute_assoc (u v w : Body) :
    substituteArrow (substituteArrow u v) w =
    substituteArrow u (substituteArrow v w) := by
  apply (observe_iff_equal _ _).mp
  intro A f x
  rw [interpret_substitute,interpret_substitute,interpret_substitute]
  apply interpret_congr
  intro y
  exact (interpret_substitute f y v w).symm

#print axioms interpret_splice
#print axioms interpret_substitute
#print axioms observe_iff_equal
#print axioms splice_assoc
#print axioms substitute_assoc

def unit : Body := .app .x
def double : Body := .app unit

def FactorsInto (u v : Body) : Prop := ∃ k, substituteArrow u k=v
def Irreducible (v : Body) : Prop :=
  v≠.x ∧ v≠unit ∧ ∀ u, FactorsInto u v → u=unit ∨ u=v

theorem splice_zero_right (a : Body) : splice a .x = a := by
  induction a with
  | x => rfl
  | app a ih => exact congrArg Body.app ih

theorem mul_zero_right (a : Body) : substituteArrow a .x = .x := by
  induction a with
  | x => rfl
  | app a ih => exact ih

theorem mul_unit_right (a : Body) : substituteArrow a unit = a := by
  induction a with
  | x => rfl
  | app a ih => exact congrArg Body.app ih

theorem splice_ne_x {b : Body} (a : Body) (hb : b≠.x) : splice a b≠.x := by
  cases a with
  | x => exact hb
  | app a => intro h; cases h

theorem applied_product_ne_x (a v : Body) (hv : v≠.x) :
    substituteArrow (.app a) v≠.x := by
  cases v with
  | x => exact False.elim (hv rfl)
  | app v => intro h; cases h

theorem double_irreducible : Irreducible double := by
  unfold Irreducible
  constructor
  · intro h
    cases h
  constructor
  · intro h
    cases h
  intro u hu
  obtain ⟨k,h⟩ := hu
  cases k with
  | x =>
    rw [mul_zero_right] at h
    cases h
  | app k =>
    cases k with
    | x => exact Or.inr ((mul_unit_right u).symm.trans h)
    | app k =>
      cases u with
      | x => cases h
      | app u =>
        cases u with
        | x => exact Or.inl rfl
        | app u =>
          have hh : .app (.app (splice k (substituteArrow (.app u) (.app (.app k))))) =
              Body.app (Body.app Body.x) := h
          have hc : splice k (substituteArrow (.app u) (.app (.app k)))=Body.x :=
            Body.app.inj (Body.app.inj hh)
          exact False.elim (splice_ne_x k (applied_product_ne_x u _ (fun h => by cases h)) hc)

#print axioms double_irreducible
end FreeProofAction

namespace TypeLevelDivision
open FreeProofAction
abbrev N (A : Type) := (A → A) → A → A
def on (t : Body) (A : Type) : N A := fun f x => interpret f x t
def EquivAt {A : Type} (u v : N A) : Prop := ∀ f x, u f x = v f x

theorem bool_third (f : Bool → Bool) (x : Bool) : f (f (f x)) = f x := by
  cases hf : f false <;> cases ht : f true <;> cases x <;> simp [hf,ht]

theorem no_same_type_half
    (H : N Bool → N Bool)
    (cong : ∀ u v, EquivAt u v → EquivAt (H u) (H v))
    (h1 : EquivAt (H (on (.app .x) Bool)) (on .x Bool))
    (h3 : EquivAt (H (on (.app (.app (.app .x))) Bool)) (on (.app .x) Bool)) :
    False := by
  have eq : EquivAt (on (.app .x) Bool) (on (.app (.app (.app .x))) Bool) :=
    fun f x => (bool_third f x).symm
  have h := cong _ _ eq Bool.not false
  have k := ((h1 Bool.not false).symm.trans h).trans (h3 Bool.not false)
  cases k

/-- Two channels represented by an implication-only selector type. -/
abbrev Slot (A : Type) := (A → A → A) → A
def pack {A : Type} (x y : A) : Slot A := fun select => select x y
def shift {A : Type} (f : A → A) (p : Slot A) : Slot A :=
  fun choose => p (fun x y => choose y (f x))
def half {A : Type} (n : N (Slot A)) : N A :=
  fun f x => n (shift f) (pack x x) (fun a _ => a)

def twice : Body → Body
  | .x => .x
  | .app t => .app (.app (twice t))

theorem even_slot {A : Type} (q : Body) (f : A → A) (x : A) :
    interpret (shift f) (pack x x) (twice q) =
      pack (interpret f x q) (interpret f x q) := by
  induction q with
  | x => rfl
  | app q ih =>
    change shift f (shift f (interpret (shift f) (pack x x) (twice q))) =
      pack (f (interpret f x q)) (f (interpret f x q))
    rw [ih]
    rfl

theorem half_exact_even {A : Type} (q : Body) :
    EquivAt (half (on (twice q) (Slot A))) (on q A) := by
  intro f x
  change (interpret (shift f) (pack x x) (twice q)) (fun a _ => a) = interpret f x q
  rw [even_slot]
  rfl

theorem half_exact_odd {A : Type} (q : Body) :
    EquivAt (half (on (.app (twice q)) (Slot A))) (on q A) := by
  intro f x
  change (shift f (interpret (shift f) (pack x x) (twice q))) (fun a _ => a) =
    interpret f x q
  rw [even_slot]
  rfl

#print axioms no_same_type_half
#print axioms half_exact_even
#print axioms half_exact_odd
end TypeLevelDivision
