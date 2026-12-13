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
namespace ProofTerms

/-- A term specifies what to do with any arrow and an input. No natural
    numbers are used in the object signature or in the operations below. -/
abbrev Program := (A : Type) → (A → A) → A → A

def zero : Program := fun _ _ x => x
def one : Program := fun _ f x => f x
def two : Program := fun _ f x => f (f x)
def three : Program := fun _ f x => f (f (f x))

def add (u v : Program) : Program := fun A f x => u A f (v A f x)
def mul (u v : Program) : Program := fun A f x => u A (v A f) x

def Same (u v : Program) : Prop := ∀ A f x, u A f x = v A f x

theorem one_add_two : Same (add one two) three := fun _ _ _ => rfl
theorem two_times_three (A : Type) (f : A → A) (x : A) :
    mul two three A f x = f (f (f (f (f (f x))))) := rfl

theorem add_zero_left (u : Program) : Same (add zero u) u := fun _ _ _ => rfl
theorem add_zero_right (u : Program) : Same (add u zero) u := fun _ _ _ => rfl
theorem add_assoc (u v w : Program) : Same (add (add u v) w) (add u (add v w)) :=
  fun _ _ _ => rfl
theorem mul_one_left (u : Program) : Same (mul one u) u := fun _ _ _ => rfl
theorem mul_one_right (u : Program) : Same (mul u one) u := fun _ _ _ => rfl
theorem mul_assoc (u v w : Program) : Same (mul (mul u v) w) (mul u (mul v w)) :=
  fun _ _ _ => rfl
theorem mul_add_left (u v w : Program) : Same (mul (add u v) w) (add (mul u w) (mul v w)) :=
  fun _ _ _ => rfl

/-- A separation test is a metatheoretic use of Bool, not part of Program. -/
theorem zero_ne_one : ¬ Same zero one := by
  intro h
  have hh := h Bool Bool.not false
  exact Bool.noConfusion hh

#print axioms one_add_two
#print axioms two_times_three
#print axioms add_assoc
#print axioms mul_assoc
#print axioms mul_add_left
#print axioms zero_ne_one
end ProofTerms

namespace ActionClassification
open ProofTerms FreeProofAction

/-- Changing the carrier along any map commuting with the chosen action
    does not change the program's instruction. No syntax occurs in this test. -/
def Uniform (u : Program) : Prop :=
  ∀ (A B : Type) (f : A → A) (g : B → B) (h : A → B),
    (∀ x, h (f x) = g (h x)) → ∀ x, h (u A f x) = u B g (h x)

def readback (u : Program) : Body := u Body Body.app Body.x
def enact (t : Body) : Program := fun _ f x => interpret f x t

theorem enact_uniform (t : Body) : Uniform (enact t) := by
  intro A B f g h commute x
  induction t with
  | x => rfl
  | app t ih =>
    change h (f (interpret f x t)) = g (interpret g (h x) t)
    exact (commute _).trans (congrArg g ih)

theorem readback_enact (t : Body) : readback (enact t) = t :=
  self_interpret t

theorem uniform_readback (u : Program) (hu : Uniform u) :
    Same (enact (readback u)) u := by
  intro A f x
  exact hu Body A Body.app f (interpret f x) (fun _ => rfl) Body.x

theorem exact_uniformity (u : Program) :
    Uniform u ↔ ∃ t : Body, Same (enact t) u := by
  constructor
  · intro hu
    exact ⟨readback u,uniform_readback u hu⟩
  · rintro ⟨t,ht⟩ A B f g h commute x
    rw [←ht A f x,←ht B g (h x)]
    exact enact_uniform t A B f g h commute x

theorem unique_encoding (t v : Body) (h : Same (enact t) (enact v)) : t=v :=
  (readback_enact t).symm.trans ((h Body Body.app Body.x).trans (readback_enact v))

theorem uniform_add {u v : Program} (hu : Uniform u) (hv : Uniform v) :
    Uniform (ProofTerms.add u v) := by
  intro A B f g h commute x
  change h (u A f (v A f x)) = u B g (v B g (h x))
  exact (hu A B f g h commute _).trans (congrArg (u B g) (hv A B f g h commute x))

theorem uniform_mul {u v : Program} (hu : Uniform u) (hv : Uniform v) :
    Uniform (ProofTerms.mul u v) := by
  intro A B f g h commute x
  exact hu A B (v A f) (v B g) h (hv A B f g h commute) x

#print axioms exact_uniformity
#print axioms unique_encoding
#print axioms uniform_add
#print axioms uniform_mul
end ActionClassification

namespace DeductionUniformity
open ProofTerms ActionClassification
inductive Ty where
  | atom
  | arr (s t : Ty)
open Ty
infixr:60 " ~> " => Ty.arr

/-- Closed deduction trees for the implicational combinators.
    This is a proof calculus, not a theory of strings or concatenation. -/
inductive Derivation : Ty → Type where
  | I (s : Ty) : Derivation (s ~> s)
  | K (s t : Ty) : Derivation (s ~> t ~> s)
  | S (s t u : Ty) : Derivation ((s ~> t ~> u) ~> (s ~> t) ~> s ~> u)
  | app {s t : Ty} : Derivation (s ~> t) → Derivation s → Derivation t

def Val (A : Type) : Ty → Type
  | .atom => A
  | .arr s t => Val A s → Val A t

def run (A : Type) {s : Ty} : Derivation s → Val A s
  | .I _ => fun x => x
  | .K _ _ => fun x _ => x
  | .S _ _ _ => fun f g x => f x (g x)
  | .app f x => run A f (run A x)

def Related {A B : Type} (R : A → B → Prop) :
    (s : Ty) → Val A s → Val B s → Prop
  | .atom, l, r => R l r
  | .arr s t, f, g =>
    ∀ l r, Related R s l r → Related R t (f l) (g r)

theorem deduction_respects_relation {A B : Type} (R : A → B → Prop)
    {s : Ty} (d : Derivation s) : Related R s (run A d) (run B d) := by
  induction d with
  | I s =>
    change ∀ l r, Related R s l r → Related R s l r
    intro l r h
    exact h
  | K s t =>
    change ∀ l r, Related R s l r → ∀ x y, Related R t x y → Related R s l r
    intro l r h x y _
    exact h
  | S s t u =>
    change ∀ f f', Related R (s ~> t ~> u) f f' →
      ∀ g g', Related R (s ~> t) g g' →
      ∀ x x', Related R s x x' → Related R u (f x (g x)) (f' x' (g' x'))
    intro f f' hf g g' hg x x' hx
    exact hf x x' hx (g x) (g' x') (hg x x' hx)
  | app f x hf hx =>
    exact hf _ _ hx

def numberProgram (d : Derivation ((atom ~> atom) ~> atom ~> atom)) :
    Program := fun A => run A d

theorem uniform_from_deduction (d : Derivation ((atom ~> atom) ~> atom ~> atom)) :
    Uniform (numberProgram d) := by
  intro A B f g h commute x
  let R : A → B → Prop := fun a b => h a = b
  have hf : Related R (atom ~> atom) f g := by
    intro a b E
    change h a = b at E
    change h (f a) = g b
    rw [←E]
    exact commute _
  exact deduction_respects_relation R d f g hf x (h x) rfl

theorem deduction_extracts_unique_body
    (d : Derivation ((atom ~> atom) ~> atom ~> atom)) :
    ∃ t : FreeProofAction.Body, Same (enact t) (numberProgram d) ∧
      ∀ v, Same (enact v) (numberProgram d) → v=t := by
  have h := uniform_readback _ (uniform_from_deduction d)
  refine ⟨readback (numberProgram d),h,?_⟩
  intro v hv
  exact unique_encoding _ _ (fun A f x => (hv A f x).trans (h A f x).symm)

#print axioms deduction_respects_relation
#print axioms uniform_from_deduction
#print axioms deduction_extracts_unique_body
end DeductionUniformity


namespace CompositionConservativity
open DeductionUniformity
open DeductionUniformity.Ty

def B (s t u : Ty) : Derivation ((t ~> u) ~> (s ~> t) ~> s ~> u) :=
  let a := t ~> u
  let b := s ~> t ~> u
  let c := (s ~> t) ~> s ~> u
  .app (.app (.S a b c) (.app (.K (b ~> c) a) (.S s t u))) (.K a s)

theorem B_unfold (A : Type) (s t u : Ty) (f : Val A (t ~> u))
    (g : Val A (s ~> t)) (x : Val A s) :
    run A (B s t u) f g x = f (g x) := rfl

/-- Only a new abbreviation node; existing rule trees retain their syntax. -/
inductive Macro : Ty → Type where
  | old {s : Ty} : Derivation s → Macro s
  | apply {s t : Ty} : Macro (s ~> t) → Macro s → Macro t
  | compose {s t u : Ty} : Macro (t ~> u) → Macro (s ~> t) → Macro (s ~> u)

def expand : {s : Ty} → Macro s → Derivation s
  | _, .old d => d
  | _, .apply f x => .app (expand f) (expand x)
  | _, @Macro.compose s t u f g =>
    .app (.app (B s t u) (expand f)) (expand g)

theorem base_exact {s : Ty} (d : Derivation s) : expand (Macro.old d) = d := rfl

theorem derives_iff (s : Ty) : Nonempty (Macro s) ↔ Nonempty (Derivation s) :=
  ⟨fun ⟨d⟩ => ⟨expand d⟩, fun ⟨d⟩ => ⟨Macro.old d⟩⟩

theorem expand_comp_rule (A : Type) {s t u : Ty}
    (f : Macro (t ~> u)) (g : Macro (s ~> t)) (x : Val A s) :
    run A (expand (.compose f g)) x = run A (expand f) (run A (expand g) x) :=
  rfl

/-- A linear context is an ordered list. Exchange is explicit; weakening
    and contraction are absent, even at the level of contexts. -/
inductive Linear : List Ty → Ty → Type where
  | use (s : Ty) : Linear [s] s
  | lam {s t : Ty} {Γ : List Ty} : Linear (Γ ++ [s]) t → Linear Γ (s ~> t)
  | app {s t : Ty} {Γ Δ : List Ty} : Linear Γ (s ~> t) → Linear Δ s → Linear (Γ ++ Δ) t
  | exchange {s t u : Ty} {Γ Δ : List Ty} :
      Linear (Γ ++ (s :: t :: Δ)) u → Linear (Γ ++ (t :: s :: Δ)) u

def B_linear (s t u : Ty) : Linear [] ((t ~> u) ~> (s ~> t) ~> s ~> u) :=
  .lam (.lam (.lam
    (Linear.app (Γ := [t ~> u]) (Δ := [s ~> t,s]) (.use (t ~> u))
      (Linear.app (Γ := [s ~> t]) (Δ := [s]) (.use (s ~> t)) (.use s)))))

#print axioms B_unfold
#print axioms derives_iff
#print axioms base_exact
#print axioms expand_comp_rule
#print axioms B_linear

end CompositionConservativity

namespace NaturalPortConservation
open DeductionUniformity DeductionUniformity.Ty CompositionConservativity

def grade : Ty → Nat × Nat
 | .atom => (0,1)
 | .arr s t => ((grade s).2 + (grade t).1, (grade s).1 + (grade t).2)

def measure : List Ty → Nat × Nat
 | [] => (0,0)
 | s::Γ => ((grade s).1 + (measure Γ).1, (grade s).2 + (measure Γ).2)

private theorem measure_append (Γ Δ : List Ty) :
    measure (Γ ++ Δ) =
      ((measure Γ).1 + (measure Δ).1, (measure Γ).2 + (measure Δ).2) := by
  induction Γ with
  | nil => exact Prod.ext (Nat.zero_add _).symm (Nat.zero_add _).symm
  | cons s Γ ih =>
    change
      ((grade s).1 + (measure (Γ ++ Δ)).1, (grade s).2 + (measure (Γ ++ Δ)).2) =
      (((grade s).1 + (measure Γ).1) + (measure Δ).1,
       ((grade s).2 + (measure Γ).2) + (measure Δ).2)
    rw [ih]
    exact Prod.ext (Nat.add_assoc _ _ _).symm (Nat.add_assoc _ _ _).symm

private theorem add_eq_both {p p' q q' : Nat} (hp : p=p') (hq : q=q') :
    p+q=p'+q' := (congrArg (fun n => n+q) hp).trans (congrArg (fun n => p'+n) hq)

private theorem swapTail (a b c : Nat) : (a+b)+c = (a+c)+b :=
  (Nat.add_assoc _ _ _).trans
    ((congrArg (fun x => a+x) (Nat.add_comm b c)).trans (Nat.add_assoc _ _ _).symm)

private theorem regroup (a b c d e : Nat) :
    (a+b)+((c+d)+e) = (c+(b+e))+(d+a) := by
  calc
    (a+b)+((c+d)+e) = ((c+d)+e)+(a+b) := Nat.add_comm _ _
    _ = ((c+d)+e)+(b+a) := congrArg (fun x => ((c+d)+e)+x) (Nat.add_comm _ _)
    _ = (((c+d)+e)+b)+a := (Nat.add_assoc _ _ _).symm
    _ = (((c+e)+d)+b)+a := congrArg (fun x => (x+b)+a) (swapTail _ _ _)
    _ = (((c+e)+b)+d)+a := congrArg (fun x => x+a) (swapTail _ _ _)
    _ = ((c+e)+b)+(d+a) := Nat.add_assoc _ _ _
    _ = ((c+b)+e)+(d+a) := congrArg (fun x => x+(d+a)) (swapTail _ _ _)
    _ = (c+(b+e))+(d+a) := congrArg (fun x => x+(d+a)) (Nat.add_assoc _ _ _)

private theorem cancelLeft (n a b : Nat) (h : n+a=n+b) : a=b :=
  match n with
  | 0 => (Nat.zero_add a).symm.trans (h.trans (Nat.zero_add b))
  | n+1 => cancelLeft n a b (Nat.succ.inj
      ((Nat.succ_add n a).symm.trans (h.trans (Nat.succ_add n b))))

private theorem cutArithmetic (gi go di do_ si so ti to_ : Nat)
    (hf : go+(so+ti)=gi+(si+to_)) (hx : do_+si=di+so) :
    (go+do_)+ti=(gi+di)+to_ := by
  apply cancelLeft (si + so)
  calc
    (si+so)+((go+do_)+ti) = (go+(so+ti))+(do_+si) := regroup _ _ _ _ _
    _ = (gi+(si+to_))+(di+so) := add_eq_both hf hx
    _ = (so+si)+((gi+di)+to_) := (regroup _ _ _ _ _).symm
    _ = (si+so)+((gi+di)+to_) := congrArg (fun x => x+((gi+di)+to_)) (Nat.add_comm _ _)

private theorem exchangeArithmetic (p a b c z : Nat) :
    (p+(a+(b+c)))+z = (p+(b+(a+c)))+z :=
  congrArg (fun x => (p+x)+z) ((Nat.add_assoc _ _ _).symm.trans
    ((congrArg (fun x => x+c) (Nat.add_comm a b)).trans (Nat.add_assoc _ _ _)))

theorem conserved {Γ : List Ty} {s : Ty} (d : Linear Γ s) :
    (measure Γ).2 + (grade s).1 = (measure Γ).1 + (grade s).2 := by
  induction d with
  | use s =>
    change ((grade s).2 + 0)+(grade s).1 = ((grade s).1 + 0)+(grade s).2
    exact (add_eq_both (Nat.add_zero _) rfl).trans
      ((Nat.add_comm _ _).trans (add_eq_both (Nat.add_zero _).symm rfl))
  | @lam s t Γ d ih =>
    rw [measure_append] at ih
    change
      ((measure Γ).2+(grade s).2)+(grade t).1 =
      ((measure Γ).1+(grade s).1)+(grade t).2 at ih
    exact (Nat.add_assoc _ _ _).symm.trans (ih.trans (Nat.add_assoc _ _ _))
  | @app s t Γ Δ f x hf hx =>
    rw [measure_append]
    exact cutArithmetic _ _ _ _ _ _ _ _ hf hx
  | @exchange s t u Γ Δ d ih =>
    rw [measure_append] at ih ⊢
    change
     ((measure Γ).2+((grade s).2+((grade t).2+(measure Δ).2)))+(grade u).1 =
     ((measure Γ).1+((grade s).1+((grade t).1+(measure Δ).1)))+(grade u).2 at ih
    change
     ((measure Γ).2+((grade t).2+((grade s).2+(measure Δ).2)))+(grade u).1 =
     ((measure Γ).1+((grade t).1+((grade s).1+(measure Δ).1)))+(grade u).2
    exact (exchangeArithmetic _ _ _ _ _).trans (ih.trans (exchangeArithmetic _ _ _ _ _))

theorem K_impossible : ¬ Nonempty (Linear [] (atom ~> atom ~> atom)) := by
  intro h
  obtain ⟨d⟩ := h
  have hh := conserved d
  change (2 : Nat) = 1 at hh
  exact (by decide : (2 : Nat) ≠ 1) hh

theorem S_impossible :
    ¬ Nonempty (Linear [] ((atom ~> atom ~> atom) ~> (atom ~> atom) ~> atom ~> atom)) := by
  intro h
  obtain ⟨d⟩ := h
  have hh := conserved d
  change (3 : Nat) = 4 at hh
  exact (by decide : (3 : Nat) ≠ 4) hh

#print axioms conserved
#print axioms K_impossible
#print axioms S_impossible
end NaturalPortConservation

namespace LinearNumerals
open DeductionUniformity DeductionUniformity.Ty CompositionConservativity

abbrev Atom := Ty.atom
abbrev Endo := Atom ~> Atom
abbrev Num := Endo ~> Endo

/-- Direct application proof of multiplication: m (n f) x. -/
def twoInputsMultiply : Linear [] (Num ~> Num ~> Num) :=
  .lam (.lam (.lam (.lam (
    Linear.app (Γ := [Num,Num,Endo]) (Δ := [Atom])
      (Linear.app (Γ := [Num]) (Δ := [Num,Endo]) (.use Num)
        (Linear.app (Γ := [Num]) (Δ := [Endo]) (.use Num) (.use Endo)))
      (.use Atom)))))

/-- Direct exact-use proof of m f₁ (n f₂ x), using distinct action inputs.
    The curried order explicitly follows the leaf order of the application tree. -/
def independentAddInputs : Linear [] (Num ~> Endo ~> Num ~> Endo ~> Atom ~> Atom) :=
  .lam (.lam (.lam (.lam (.lam (
    Linear.app (Γ := [Num,Endo]) (Δ := [Num,Endo,Atom])
      (Linear.app (Γ := [Num]) (Δ := [Endo]) (.use Num) (.use Endo))
      (Linear.app (Γ := [Num,Endo]) (Δ := [Atom])
        (Linear.app (Γ := [Num]) (Δ := [Endo]) (.use Num) (.use Endo))
        (.use Atom)))))))

/-- A closed exact-use combinatory language: identity, compose, exchange, pass. -/
inductive Core : Ty → Type where
  | I (s : Ty) : Core (s ~> s)
  | B (s t u : Ty) : Core ((t ~> u) ~> (s ~> t) ~> s ~> u)
  | C (s t u : Ty) : Core ((s ~> t ~> u) ~> t ~> s ~> u)
  | app {s t : Ty} : Core (s ~> t) → Core s → Core t

def eval {s : Ty} : Core s → Val Nat s
  | .I _ => fun x => x
  | .B _ _ _ => fun f g x => f (g x)
  | .C _ _ _ => fun f y x => f x y
  | .app f x => eval f (eval x)

/-- Shift is measured only in this test model. For arrows, passing an
    argument adds its shift to the shift associated with the function. -/
def Shift : (s : Ty) → Nat → Val Nat s → Val Nat s → Prop
  | .atom, k, x, y => (show Nat from y)=(show Nat from x)+k
  | .arr s t, k, f, g => ∀ j x y, Shift s j x y → Shift t (k+j) (f x) (g y)

theorem preserves_shift {s : Ty} (d : Core s) : Shift s 0 (eval d) (eval d) := by
  induction d with
  | I s =>
    intro k x y h
    change Shift s (0+k) x y
    rw [Nat.zero_add]
    exact h
  | B s t u =>
    intro r f f' hf q g g' hg k x x' hx
    change Shift u (((0+r)+q)+k) (f (g x)) (f' (g' x'))
    rw [Nat.zero_add, Nat.add_assoc]
    exact hf (q+k) (g x) (g' x') (hg k x x' hx)
  | C s t u =>
    intro r f f' hf q y y' hy k x x' hx
    change Shift u (((0+r)+q)+k) (f x y) (f' x' y')
    rw [Nat.zero_add,show r+q+k=r+k+q by
      rw [Nat.add_assoc,Nat.add_comm q k,←Nat.add_assoc]]
    exact hf k x x' hx q y y' hy
  | app f x hf hx =>
    change Shift _ 0 ((eval f) (eval x)) ((eval f) (eval x))
    exact hf 0 (eval x) (eval x) hx

def once : Val Nat Num := fun f x => f x
theorem once_shift : Shift Num 0 once once := by
  intro k f g h j x y hj
  change Shift Atom (0+k+j) (f x) (g y)
  rw [Nat.zero_add]
  exact h j x y hj

theorem step_shift : Shift Endo 1 (fun x => x) Nat.succ := by
  change ∀ (j x y : Nat), y=x+j → Nat.succ y=x+(1+j)
  intro j x y h
  rw [h,Nat.add_comm 1 j,←Nat.add_assoc]

/-- Exact separation for the numeral addition behavior, not merely
    failure to type the usual implementation. -/
theorem no_linear_addition (d : Core (Num ~> Num ~> Num))
    (had : ∀ (f : Nat→Nat) (x : Nat), eval d once once f x = f (f x)) : False := by
  have h := preserves_shift d 0 once once once_shift 0 once once once_shift
    1 (fun x => x) Nat.succ step_shift 0 (0:Nat) (0:Nat) rfl
  change (show Nat from eval d once once Nat.succ (0:Nat)) =
    (show Nat from eval d once once (fun x => x) (0:Nat)) + 1 at h
  apply (by decide : (2:Nat)≠1)
  calc
    2 = (show Nat from eval d once once Nat.succ (0:Nat)) := (had Nat.succ 0).symm
    _ = (show Nat from eval d once once (fun x => x) (0:Nat)) + 1 := h
    _ = 1 := congrArg (fun n : Nat => n+1) (had (fun x : Nat => x) 0)
#print axioms independentAddInputs
#print axioms preserves_shift
#print axioms no_linear_addition
end LinearNumerals

namespace AffineNumerals
open DeductionUniformity DeductionUniformity.Ty LinearNumerals

inductive Core : Ty → Type where
  | I (s : Ty) : Core (s ~> s)
  | B (s t u : Ty) : Core ((t ~> u) ~> (s ~> t) ~> s ~> u)
  | C (s t u : Ty) : Core ((s ~> t ~> u) ~> t ~> s ~> u)
  | K (s t : Ty) : Core (s ~> t ~> s)
  | app {s t : Ty} : Core (s ~> t) → Core s → Core t

def eval (A : Type) {s : Ty} : Core s → Val A s
  | .I _ => fun x => x
  | .B _ _ _ => fun f g x => f (g x)
  | .C _ _ _ => fun f y x => f x y
  | .K _ _ => fun x _ => x
  | .app f x => eval A f (eval A x)

def Allowance : (s : Ty) → Nat → Val Nat s → Val Nat s → Prop
  | .atom, j, x, y => (show Nat from x)≤(show Nat from y) ∧
                     (show Nat from y)≤(show Nat from x)+j
  | .arr s t, j, f, g =>
    ∀ k x y, Allowance s k x y → Allowance t (j+k) (f x) (g y)

theorem widen (s : Ty) {i j : Nat} (h : i≤j) {f g : Val Nat s}
    (r : Allowance s i f g) : Allowance s j f g := by
  induction s generalizing i j with
  | atom => exact ⟨r.1,Nat.le_trans r.2 (Nat.add_le_add_left h _)⟩
  | arr s t ihs iht =>
    intro k x y hxy
    exact iht (Nat.add_le_add_right h k) (r k x y hxy)

theorem affine_allowance {s : Ty} (p : Core s) :
    Allowance s 0 (eval Nat p) (eval Nat p) := by
  induction p with
  | I s =>
    intro k x y h
    change Allowance s (0+k) x y
    rw [Nat.zero_add]
    exact h
  | B s t u =>
    intro r f f' hf q g g' hg k x x' hx
    change Allowance u (((0+r)+q)+k) (f (g x)) (f' (g' x'))
    rw [Nat.zero_add, Nat.add_assoc]
    exact hf (q+k) (g x) (g' x') (hg k x x' hx)
  | C s t u =>
    intro r f f' hf q y y' hy k x x' hx
    change Allowance u (((0+r)+q)+k) (f x y) (f' x' y')
    rw [Nat.zero_add,show r+q+k=r+k+q by
      rw [Nat.add_assoc,Nat.add_comm q k,←Nat.add_assoc]]
    exact hf k x x' hx q y y' hy
  | K s t =>
    intro r x x' hx q y y' hy
    change Allowance s ((0+r)+q) x x'
    rw [Nat.zero_add]
    exact widen s (Nat.le_add_right r q) hx
  | app f x hf hx => exact hf 0 (eval Nat x) (eval Nat x) hx

def onceA (A : Type) : Val A Num := fun f x => f x

theorem once_allowance : Allowance Num 0 (onceA Nat) (onceA Nat) := by
  intro k f g h j x y hj
  change Allowance Atom (0+k+j) (f x) (g y)
  rw [Nat.zero_add]
  exact h j x y hj

theorem identity_to_step : Allowance Endo 1 (fun x => x) Nat.succ := by
  change ∀ (j x y : Nat), x≤y ∧ y≤x+j → x≤y+1 ∧ y+1≤x+(1+j)
  intro j x y h
  refine ⟨Nat.le_trans h.1 (Nat.le_succ y),?_⟩
  rw [Nat.add_comm 1 j,←Nat.add_assoc]
  exact Nat.add_le_add_right h.2 1

theorem respects {A B : Type} (R : A → B → Prop) {s : Ty} (p : Core s) :
    Related R s (eval A p) (eval B p) := by
  induction p with
  | I s => intro x y h; exact h
  | B s t u => intro f f' hf g g' hg x y h; exact hf _ _ (hg _ _ h)
  | C s t u => intro f f' hf y y' hy x x' hx; exact hf _ _ hx _ _ hy
  | K s t => intro x y h z w hzw; exact h
  | app f x hf hx => exact hf _ _ hx

def oneSlice (p : Core (Num ~> Num ~> Num)) : ProofTerms.Program :=
  fun A => eval A p (onceA A) (onceA A)

theorem one_slice_uniform (p : Core (Num ~> Num ~> Num)) :
    ActionClassification.Uniform (oneSlice p) := by
  intro A B f g h commute x
  let R : A → B → Prop := fun a b => h a=b
  have hone : Related R Num (onceA A) (onceA B) := by
    intro u v huv a b hab
    exact huv a b hab
  have hf : Related R Endo f g := by
    intro a b hab
    change h a=b at hab
    change h (f a)=g b
    rw [←hab]
    exact commute a
  exact respects R p (onceA A) (onceA B) hone (onceA A) (onceA B) hone f g hf x (h x) rfl

theorem one_slice_at_most_step (p : Core (Num ~> Num ~> Num)) :
    oneSlice p Nat Nat.succ 0 ≤ oneSlice p Nat (fun x => x) 0+1 := by
  have h := affine_allowance p
    0 (onceA Nat) (onceA Nat) once_allowance
    0 (onceA Nat) (onceA Nat) once_allowance
    1 (fun x => x) Nat.succ identity_to_step
    0 (0:Nat) (0:Nat) ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  exact h.2

open ProofTerms ActionClassification FreeProofAction

theorem id_on_body (t : Body) : interpret (fun x : Nat => x) 0 t=0 := by
  induction t with
  | x => rfl
  | app t ih => exact ih

-- Sharper than testing a written expression: an arbitrary BCK derivation
-- is either zero or successor on its entire one/one slice.
theorem exact_one_slice (p : Core (Num ~> Num ~> Num)) :
    Same (oneSlice p) ProofTerms.zero ∨ Same (oneSlice p) ProofTerms.one := by
  obtain ⟨t,ht⟩ := (exact_uniformity (oneSlice p)).mp (one_slice_uniform p)
  have h := one_slice_at_most_step p
  rw [←ht Nat Nat.succ 0,←ht Nat (fun x => x) 0] at h
  change interpret Nat.succ 0 t≤interpret (fun x=>x) 0 t + 1 at h
  rw [id_on_body t] at h
  cases t with
  | x => exact Or.inl (fun A f x => (ht A f x).symm)
  | app t =>
    cases t with
    | x => exact Or.inr (fun A f x => (ht A f x).symm)
    | app t =>
      change Nat.succ (Nat.succ (interpret Nat.succ 0 t))≤1 at h
      have hlo : 2≤Nat.succ (Nat.succ (interpret Nat.succ 0 t)) :=
        Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
      exact False.elim ((by decide : ¬(2:Nat)≤1) (Nat.le_trans hlo h))

theorem no_affine_addition (p : Core (Num ~> Num ~> Num))
    (had : ∀ f x, oneSlice p Nat f x=f (f x)) : False := by
  have h := one_slice_at_most_step p
  rw [had Nat.succ 0,had (fun x=>x) 0] at h
  exact (by decide : ¬(2:Nat)≤1) h

def ignoreNumerals {s : Ty} (p : Core s) : Core (Num ~> Num ~> s) :=
  .app (.K (Num ~> s) Num) (.app (.K s Num) p)

def zeroPlan : Core (Num ~> Num ~> Num) :=
  ignoreNumerals (.app (.K Endo Endo) (.I Atom))
def onePlan : Core (Num ~> Num ~> Num) := ignoreNumerals (.I Endo)

theorem both_behaviors_real :
    Same (oneSlice zeroPlan) ProofTerms.zero ∧ Same (oneSlice onePlan) ProofTerms.one :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

#print axioms widen
#print axioms affine_allowance
#print axioms one_slice_uniform
#print axioms exact_one_slice
#print axioms no_affine_addition
#print axioms both_behaviors_real

end AffineNumerals

namespace AffineChannelTransport
open DeductionUniformity DeductionUniformity.Ty LinearNumerals

-- Input order is m, f, n, g; B builds composition without sharing.
def independent : AffineNumerals.Core (Num ~> Endo ~> Num ~> Num) :=
  .app (.B Endo Endo (Num ~> Num))
    (.app
      (.app (.B Endo Num (Num ~> Num)) (.B Endo Endo Endo))
      (.B Atom Atom Atom))

theorem independent_run (A : Type) (m n : Val A Num)
    (f g : Val A Endo) (x : A) :
    AffineNumerals.eval A independent m f n g x = m f (n g x) := rfl

def grouped : AffineNumerals.Core (Num ~> Num ~> Endo ~> Num) :=
  .app
    (.app (.B Num (Endo ~> Num ~> Num) (Num ~> Endo ~> Num)) (.C Endo Num Num))
    independent

theorem grouped_run (A : Type) (m n : Val A Num)
    (f g : Val A Endo) (x : A) :
    AffineNumerals.eval A grouped m n f g x = m f (n g x) := rfl

open FreeProofAction

theorem diagonal_transports_splice (A : Type) (u v : Body) (f : A → A) (x : A) :
    AffineNumerals.eval A grouped (ActionClassification.enact u A)
      (ActionClassification.enact v A) f f x = interpret f x (splice u v) :=
  (interpret_splice f x u v).symm

-- The index counts physical applications of the shared-input primitive,
-- not equalities of distinct channel values in the observing model.
inductive Extended : Ty → Nat → Type where
  | aff {s : Ty} (p : AffineNumerals.Core s) : Extended s 0
  | diag (s t : Ty) : Extended ((s ~> s ~> t) ~> s ~> t) 1
  | app {s t : Ty} {i j : Nat} : Extended (s ~> t) i → Extended s j → Extended t (i+j)

def run (A : Type) {s : Ty} {j : Nat} : Extended s j → Val A s
  | .aff p => AffineNumerals.eval A p
  | .diag _ _ => fun b x => b x x
  | .app f x => run A f (run A x)

theorem erase_zero {s : Ty} {j : Nat} (p : Extended s j) (z : j=0) :
    ∃ w : AffineNumerals.Core s, ∀ A, run A p = AffineNumerals.eval A w := by
  induction p with
  | aff p => exact ⟨p,fun _ => rfl⟩
  | diag a b => cases z
  | @app a b i j f x hf hx =>
    have zi : i=0 := Nat.eq_zero_of_le_zero (z ▸ Nat.le_add_right i j)
    have zj : j=0 := Nat.eq_zero_of_le_zero (z ▸ Nat.le_add_left j i)
    obtain ⟨f',hf'⟩ := hf zi
    obtain ⟨x',hx'⟩ := hx zj
    refine ⟨.app f' x',?_⟩
    intro A
    change run A f (run A x) = AffineNumerals.eval A f' (AffineNumerals.eval A x')
    rw [hf' A,hx' A]

def oneAlias : Extended (Num ~> Num ~> Num) 1 :=
  .app
    (.app (.aff (.B Num (Num ~> Endo ~> Num) (Num ~> Num)))
      (.app (.aff (.B Num (Endo ~> Num) Num)) (.diag Endo Endo)))
    (.aff grouped)

theorem one_alias_run (A : Type) (m n : Val A Num) (f : Val A Endo) (x : A) :
    run A oneAlias m n f x = m f (n f x) := rfl

def ImplementsAdd {j : Nat} (p : Extended (Num ~> Num ~> Num) j) : Prop :=
  ∀ (A : Type) (m n : Val A Num) (f : Val A Endo) (x : A),
    run A p m n f x = m f (n f x)

theorem alias_minimal {j : Nat} {p : Extended (Num ~> Num ~> Num) j}
    (h : ImplementsAdd p) : 1≤j := by
  cases j with
  | zero =>
    obtain ⟨q,eq⟩ := erase_zero p rfl
    refine False.elim (AffineNumerals.no_affine_addition q ?_)
    intro f x
    have e := h Nat (AffineNumerals.onceA Nat) (AffineNumerals.onceA Nat) f x
    rw [eq Nat] at e
    exact e
  | succ j => exact Nat.succ_le_succ (Nat.zero_le j)

theorem exact_alias_budget :
    ImplementsAdd oneAlias ∧
      ∀ {j : Nat} {p : Extended (Num ~> Num ~> Num) j}, ImplementsAdd p → 1≤j :=
  ⟨one_alias_run,fun h => alias_minimal h⟩

#print axioms independent_run
#print axioms grouped_run
#print axioms diagonal_transports_splice
#print axioms erase_zero
#print axioms one_alias_run
#print axioms alias_minimal
#print axioms exact_alias_budget
end AffineChannelTransport

namespace AffineTwoActionReadback
open DeductionUniformity DeductionUniformity.Ty AffineNumerals
open LinearNumerals (Atom Endo Num)

inductive Word where
  | x
  | push (b : Bool) (w : Word)

def observe {A : Type} (l r : A→A) (x : A) : Word → A
  | .x => x
  | .push true w => l (observe l r x w)
  | .push false w => r (observe l r x w)

def uses (b : Bool) : Word → Nat
  | .x => 0
  | .push a w => uses b w + if a=b then 1 else 0

abbrev SliceTy := Num ~> Num ~> Endo ~> Num

def runSlice (p : Core SliceTy) (A : Type) (l r : A→A) (x : A) : A :=
  eval A p (onceA A) (onceA A) l r x

def readWord (p : Core SliceTy) : Word :=
  runSlice p Word (.push true) (.push false) .x

theorem observe_readWord (p : Core SliceTy) (A : Type) (l r : A→A) (x : A) :
    observe l r x (readWord p) = runSlice p A l r x := by
  let R : Word→A→Prop := fun w a => observe l r x w=a
  have h1 : Related R Num (onceA Word) (onceA A) :=
    fun _ _ h _ _ ht => h _ _ ht
  have hl : Related R Endo (Word.push true) l :=
    fun w a e => congrArg l e
  have hr : Related R Endo (Word.push false) r :=
    fun w a e => congrArg r e
  exact respects R p (onceA Word) (onceA A) h1 (onceA Word) (onceA A) h1
    (Word.push true) l hl (Word.push false) r hr Word.x x rfl

theorem self_word (w : Word) : observe (.push true) (.push false) Word.x w=w := by
  induction w with
  | x => rfl
  | push b w ih => cases b <;> exact congrArg (Word.push _) ih

theorem unique_readWord (p : Core SliceTy) (w : Word)
    (h : ∀ A l r x, observe l r x w = runSlice p A l r x) : w = readWord p :=
  (self_word w).symm.trans (h Word (.push true) (.push false) .x)

def probe (b a : Bool) (z : Nat) : Nat := if a=b then z+1 else z

theorem measure (b : Bool) (w : Word) :
    observe (probe b true) (probe b false) 0 w=uses b w := by
  induction w with
  | x => rfl
  | push a w ih =>
    cases a <;> cases b
    · exact congrArg Nat.succ ih
    · exact ih
    · exact ih
    · exact congrArg Nat.succ ih

private theorem id_probe :
    Allowance Endo 0 (fun (x : Nat) => x) (fun x => x) :=
  by
    intro k x y h
    change Allowance Atom (0+k) x y
    rw [Nat.zero_add]
    exact h

private theorem zero_probe : Allowance Atom 0 (0:Nat) (0:Nat) :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem baseline (p : Core SliceTy) :
    runSlice p Nat (fun y => y) (fun y => y) 0 = 0 := by
  rw [←observe_readWord]
  generalize readWord p = w
  induction w with
  | x => rfl
  | push b w ih => cases b <;> exact ih

theorem each_port_at_most_one (p : Core SliceTy) (b : Bool) :
    uses b (readWord p) ≤ 1 := by
  rw [←measure,observe_readWord]
  have h := affine_allowance p 0 (onceA Nat) (onceA Nat) once_allowance
    0 (onceA Nat) (onceA Nat) once_allowance
  cases b with
  | false =>
    have h' := h 0 (fun x=>x) (fun x=>x) id_probe
      1 (fun x=>x) Nat.succ identity_to_step 0 (0:Nat) (0:Nat) zero_probe
    have ht : runSlice p Nat (probe false true) (probe false false) 0 ≤
      runSlice p Nat (fun x=>x) (fun x=>x) 0 + 1 := h'.2
    rwa [baseline] at ht
  | true =>
    have h' := h 1 (fun x=>x) Nat.succ identity_to_step
      0 (fun x=>x) (fun x=>x) id_probe 0 (0:Nat) (0:Nat) zero_probe
    have ht : runSlice p Nat (probe true true) (probe true false) 0 ≤
      runSlice p Nat (fun x=>x) (fun x=>x) 0 + 1 := h'.2
    rwa [baseline] at ht

inductive Allowed : Word → Prop where
  | none : Allowed .x
  | left : Allowed (.push true .x)
  | right : Allowed (.push false .x)
  | lr : Allowed (.push true (.push false .x))
  | rl : Allowed (.push false (.push true .x))

theorem allowed_of_bounds (w : Word) (hl : uses true w≤1) (hr : uses false w≤1) :
    Allowed w := by
  cases w with
  | x => exact .none
  | push a w =>
    cases w with
    | x => cases a; exact .right; exact .left
    | push b w =>
      cases w with
      | x =>
        cases a <;> cases b
        · contradiction
        · exact .rl
        · exact .lr
        · contradiction
      | push c w =>
        cases a <;> cases b <;> cases c <;> first
        | exact False.elim ((Nat.not_succ_le_zero _) (Nat.le_of_succ_le_succ hl))
        | exact False.elim ((Nat.not_succ_le_zero _) (Nat.le_of_succ_le_succ hr))

theorem exact_two_port_slice (p : Core SliceTy) :
    ∃ w : Word, Allowed w ∧
      (∀ A l r x, observe l r x w = runSlice p A l r x) ∧
      ∀ v, (∀ A l r x, observe l r x v = runSlice p A l r x) → v=w :=
  ⟨readWord p,allowed_of_bounds _ (each_port_at_most_one p true)
    (each_port_at_most_one p false),observe_readWord p,unique_readWord p⟩

def zeroActions : Core (Endo ~> Endo ~> Endo) :=
  .app (.K (Endo ~> Endo) Endo) (.app (.K Endo Endo) (.I Atom))

def rightAction : Core (Endo ~> Endo ~> Endo) :=
  .app (.K (Endo ~> Endo) Endo) (.I Endo)

theorem all_five_realizable {w : Word} (h : Allowed w) :
    ∃ p : Core SliceTy, ∀ A l r x, observe l r x w = runSlice p A l r x := by
  cases h with
  | none => exact ⟨ignoreNumerals zeroActions,fun _ _ _ _ => rfl⟩
  | left => exact ⟨ignoreNumerals (.K Endo Endo),fun _ _ _ _ => rfl⟩
  | right => exact ⟨ignoreNumerals rightAction,fun _ _ _ _ => rfl⟩
  | lr => exact ⟨AffineChannelTransport.grouped,fun _ _ _ _ => rfl⟩
  | rl => exact ⟨ignoreNumerals (.app (.C Endo Endo Endo) (.B Atom Atom Atom)),
      fun _ _ _ _ => rfl⟩

#print axioms observe_readWord
#print axioms unique_readWord
#print axioms each_port_at_most_one
#print axioms allowed_of_bounds
#print axioms exact_two_port_slice
#print axioms all_five_realizable
end AffineTwoActionReadback
