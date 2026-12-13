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

namespace TypeLevelDivision.Third
open FreeProofAction
abbrev Select (A : Type) := A → A → A → A
abbrev Slots (A : Type) := Select A → A
def pack {A : Type} (a b c : A) : Slots A := fun sel => sel a b c
def turn {A : Type} (f : A → A) (p : Slots A) : Slots A :=
  fun sel => p (fun a b c => sel b c (f a))
def first {A : Type} : Select A := fun a _ _ => a
def second {A : Type} : Select A := fun _ b _ => b
def third {A : Type} : Select A := fun _ _ c => c
def divide {A : Type} (n : N (Slots A)) : N A :=
  fun f x => n (turn f) (pack x x x) first
def remainder {A : Type} (n : N (Slots A)) : Select A :=
  fun a b c => n (turn id) (pack a b c) first

def tripled : Body → Body
  | .x => .x
  | .app t => .app (.app (.app (tripled t)))

theorem fullBlock {A : Type} (f : A → A) (q : Body) (a b c : A) :
    interpret (turn f) (pack a b c) (tripled q) =
      pack (interpret f a q) (interpret f b q) (interpret f c q) := by
  induction q with
  | x => rfl
  | app q ih =>
    change turn f (turn f (turn f (interpret (turn f) (pack a b c) (tripled q)))) =
      pack (f (interpret f a q)) (f (interpret f b q)) (f (interpret f c q))
    rw [ih]
    rfl

theorem quot_exact0 {A : Type} (q : Body) :
    EquivAt (divide (on (tripled q) (Slots A))) (on q A) := by
  intro f x
  change interpret (turn f) (pack x x x) (tripled q) first = interpret f x q
  rw [fullBlock]
  rfl

theorem quot_exact1 {A : Type} (q : Body) :
    EquivAt (divide (on (.app (tripled q)) (Slots A))) (on q A) := by
  intro f x
  change turn f (interpret (turn f) (pack x x x) (tripled q)) first = interpret f x q
  rw [fullBlock]
  rfl

theorem quot_exact2 {A : Type} (q : Body) :
    EquivAt (divide (on (.app (.app (tripled q))) (Slots A))) (on q A) := by
  intro f x
  change turn f (turn f (interpret (turn f) (pack x x x) (tripled q))) first = interpret f x q
  rw [fullBlock]
  rfl

theorem interpret_id {A : Type} (q : Body) (a : A) : interpret id a q = a := by
  induction q with
  | x => rfl
  | app q ih => exact ih

theorem rem_exact0 {A : Type} (q : Body) (a b c : A) :
    remainder (on (tripled q) (Slots A)) a b c = a := by
  change interpret (turn id) (pack a b c) (tripled q) first = a
  rw [fullBlock]
  exact interpret_id q a

theorem rem_exact1 {A : Type} (q : Body) (a b c : A) :
    remainder (on (.app (tripled q)) (Slots A)) a b c = b := by
  change turn id (interpret (turn id) (pack a b c) (tripled q)) first = b
  rw [fullBlock]
  exact interpret_id q b

theorem rem_exact2 {A : Type} (q : Body) (a b c : A) :
    remainder (on (.app (.app (tripled q))) (Slots A)) a b c = c := by
  change turn id (turn id (interpret (turn id) (pack a b c) (tripled q))) first = c
  rw [fullBlock]
  exact interpret_id q c

/-- No arithmetic in the code above: this stage verifies that the shape families are exhaustive. -/
theorem cover (t : Body) : ∃ q, t = tripled q ∨ t = .app (tripled q) ∨
    t = .app (.app (tripled q)) := by
  induction t with
  | x => exact ⟨.x, Or.inl rfl⟩
  | app t ih =>
    obtain ⟨q, h | h | h⟩ := ih
    · exact ⟨q, Or.inr (Or.inl (congrArg Body.app h))⟩
    · exact ⟨q, Or.inr (Or.inr (congrArg Body.app h))⟩
    · exact ⟨.app q, Or.inl (congrArg Body.app h)⟩

#print axioms fullBlock
#print axioms quot_exact0
#print axioms quot_exact1
#print axioms quot_exact2
#print axioms rem_exact0
#print axioms rem_exact1
#print axioms rem_exact2
#print axioms cover
end TypeLevelDivision.Third

namespace TypeLevelDivision.SameCarrier
open FreeProofAction

def iterate (A : Type) : Nat → N A
  | 0 => fun _ x => x
  | n+1 => fun f x => f (iterate A n f x)

theorem bool_period_after_one (n : Nat) (f : Bool → Bool) (x : Bool) :
    iterate Bool (n+1) f x = iterate Bool (n+3) f x := by
  induction n with
  | zero => exact (bool_third f x).symm
  | succ n ih => exact congrArg f ih

theorem no_fixed_same_carrier (g : Nat) (hg : 2 ≤ g)
    (H : N Bool → N Bool) (cong : ∀ u v, EquivAt u v → EquivAt (H u) (H v))
    (correct : ∀ n, EquivAt (H (iterate Bool n)) (iterate Bool (n/g))) :
    False := by
  let k := g-2
  have h₁ : (k+1)/g=0 := Nat.div_eq_of_lt (by dsimp [k]; omega)
  have h₂ : (k+3)/g=1 := by
    apply Nat.div_eq_of_lt_le <;> dsimp [k] <;> omega
  have h := cong _ _ (bool_period_after_one k) Bool.not false
  have l := correct (k+1) Bool.not false
  have r := correct (k+3) Bool.not false
  rw [h₁] at l
  rw [h₂] at r
  have eq := l.symm.trans (h.trans r)
  cases eq

#print axioms no_fixed_same_carrier
end TypeLevelDivision.SameCarrier

namespace TypeLevelDivision.SameCarrier
def AxiomFreeAlias {A : Type} (cutoff period : Nat) : Prop :=
  ∀ n, cutoff ≤ n → EquivAt (iterate A n) (iterate A (n+period))

/-- Finite-carrier pigeonhole may discharge eventual aliasing separately.
    Here only its exact observational consequence is needed. -/
theorem no_variable_division_of_alias {A : Type} (cutoff period : Nat)
    (hp : 0 < period) (alias : @AxiomFreeAlias A cutoff period)
    (H : Nat → N A → N Bool)
    (respect : ∀ g u v, EquivAt u v → EquivAt (H g u) (H g v))
    (correct : ∀ g n, 0 < g → EquivAt (H g (iterate A n)) (iterate Bool (n/g))) :
    False := by
  let n := cutoff + period
  let g := n+1
  have hg : 0 < g := by dsimp [g]; omega
  have le : cutoff ≤ n := by dsimp [n]; omega
  have h₁ : n/g = 0 := Nat.div_eq_of_lt (by dsimp [g]; omega)
  have h₂ : (n+period)/g = 1 := by
    apply Nat.div_eq_of_lt_le <;> dsimp [g,n] <;> omega
  have h := respect g _ _ (alias n le) Bool.not false
  have l := correct g n hg Bool.not false
  have r := correct g (n+period) hg Bool.not false
  rw [h₁] at l
  rw [h₂] at r
  have eq := l.symm.trans (h.trans r)
  cases eq

#print axioms no_variable_division_of_alias
end TypeLevelDivision.SameCarrier

namespace TypeLevelDivision.Third
open FreeProofAction

def length : Body → Nat
  | .x => 0
  | .app t => length t + 1

theorem length_triple (t : Body) : length (tripled t) = 3*length t := by
  induction t with
  | x => rfl
  | app t ih =>
    change length (tripled t) + 1 + 1 + 1 = 3*(length t + 1)
    omega

theorem interpret_by_length {A : Type} (t : Body) (f : A → A) (x : A) :
    interpret f x t = SameCarrier.iterate A (length t) f x := by
  induction t with
  | x => rfl
  | app t ih => exact congrArg f ih

theorem quotient_exact {A : Type} (t : Body) :
    EquivAt (divide (on t (Slots A))) (SameCarrier.iterate A (length t/3)) := by
  obtain ⟨q,h | h | h⟩ := cover t <;> subst t <;> intro f x
  · have E : length (tripled q)/3 = length q := by rw [length_triple]; omega
    rw [E, ← interpret_by_length q f x]
    exact quot_exact0 q f x
  · have E : length (.app (tripled q))/3 = length q := by
      change (length (tripled q)+1)/3 = _
      rw [length_triple]
      omega
    rw [E, ← interpret_by_length q f x]
    exact quot_exact1 q f x
  · have E : length (.app (.app (tripled q)))/3 = length q := by
      change (length (tripled q)+1+1)/3 = _
      rw [length_triple]
      omega
    rw [E, ← interpret_by_length q f x]
    exact quot_exact2 q f x

theorem remainder_exact {A : Type} (t : Body) (a b c : A) :
    remainder (on t (Slots A)) a b c =
      if length t % 3 = 0 then a else if length t % 3 = 1 then b else c := by
  obtain ⟨q,h | h | h⟩ := cover t <;> subst t
  · have E : length (tripled q)%3 = 0 := by rw [length_triple]; omega
    rw [E]
    exact rem_exact0 q a b c
  · have E : length (.app (tripled q))%3 = 1 := by
      change (length (tripled q)+1)%3 = 1
      rw [length_triple]
      omega
    rw [E]
    exact rem_exact1 q a b c
  · have E : length (.app (.app (tripled q)))%3 = 2 := by
      change (length (tripled q)+1+1)%3 = 2
      rw [length_triple]
      omega
    rw [E]
    exact rem_exact2 q a b c

#print axioms quotient_exact
#print axioms remainder_exact
end TypeLevelDivision.Third
