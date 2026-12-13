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

namespace NaturalPortConservation
open LinearNumerals DeductionUniformity DeductionUniformity.Ty CompositionConservativity

/-- One type-sensitive interface: evidence may be reused only when its
    port balance is neutral. It may not be thrown away. -/
inductive BalancedProof : List Ty → Ty → Type where
  | use (s : Ty) : BalancedProof [s] s
  | lam {s t : Ty} {Γ : List Ty} : BalancedProof (Γ ++ [s]) t → BalancedProof Γ (s ~> t)
  | app {s t : Ty} {Γ Δ : List Ty} :
      BalancedProof Γ (s ~> t) → BalancedProof Δ s → BalancedProof (Γ ++ Δ) t
  | exchange {s t u : Ty} {Γ Δ : List Ty} :
      BalancedProof (Γ ++ (s :: t :: Δ)) u → BalancedProof (Γ ++ (t :: s :: Δ)) u
  | reuse {s t : Ty} {Γ Δ : List Ty} :
      (grade s).1=(grade s).2 →
      BalancedProof (Γ ++ (s :: s :: Δ)) t → BalancedProof (Γ ++ (s :: Δ)) t

def embedLinear {Γ : List Ty} {s : Ty} : Linear Γ s → BalancedProof Γ s
  | .use a => .use a
  | .lam t => .lam (embedLinear t)
  | .app f x => .app (embedLinear f) (embedLinear x)
  | .exchange t => .exchange (embedLinear t)

/-- The two occurrences of the action are merged in exactly one reuse step. -/
def balancedAdd : BalancedProof [] (Num ~> Num ~> Num) :=
 .lam (.lam (.lam (.lam
   (BalancedProof.reuse (Γ := [Num,Num]) (Δ := [Atom]) (s := Endo) (t := Atom) rfl
     (BalancedProof.exchange (Γ := [Num]) (Δ := [Endo,Atom])
       (BalancedProof.app (Γ := [Num,Endo]) (Δ := [Num,Endo,Atom])
         (BalancedProof.app (Γ := [Num]) (Δ := [Endo]) (.use Num) (.use Endo))
         (BalancedProof.app (Γ := [Num,Endo]) (Δ := [Atom])
           (BalancedProof.app (Γ := [Num]) (Δ := [Endo]) (.use Num) (.use Endo)) (.use Atom))))))))

theorem balanced_conserved {Γ : List Ty} {s : Ty} (d : BalancedProof Γ s) :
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

  | @reuse s t Γ Δ balance d ih =>
    rw [measure_append] at ih ⊢
    change ((measure Γ).2+((grade s).2+((grade s).2+(measure Δ).2)))+(grade t).1 =
           ((measure Γ).1+((grade s).1+((grade s).1+(measure Δ).1)))+(grade t).2 at ih
    change ((measure Γ).2+((grade s).2+(measure Δ).2))+(grade t).1 =
           ((measure Γ).1+((grade s).1+(measure Δ).1))+(grade t).2
    have bring (a b c d : Nat) : (a+(b+(b+c)))+d = b+((a+(b+c))+d) := by
      rw [←Nat.add_assoc a b (b+c),Nat.add_comm a b,Nat.add_assoc b a (b+c),Nat.add_assoc]
    apply cancelLeft (grade s).1
    calc
      _ = (grade s).2 + (((measure Γ).2+((grade s).2+(measure Δ).2))+(grade t).1) :=
        congrArg (fun b : Nat => b+(((measure Γ).2+((grade s).2+(measure Δ).2))+(grade t).1)) balance
      _ = _ := (bring _ _ _ _).symm
      _ = _ := ih
      _ = _ := bring _ _ _ _

theorem atom_discard_still_impossible :
    ¬ Nonempty (BalancedProof [] (atom ~> atom ~> atom)) := by
  rintro ⟨d⟩
  have h := balanced_conserved d
  change (2:Nat)=1 at h
  exact (by decide : (2:Nat)≠1) h

theorem atom_share_still_impossible :
    ¬ Nonempty (BalancedProof [] ((atom ~> atom ~> atom) ~> (atom ~> atom) ~> atom ~> atom)) := by
  rintro ⟨d⟩
  have h := balanced_conserved d
  change (3:Nat)=4 at h
  exact (by decide : (3:Nat)≠4) h

#print axioms embedLinear
#print axioms balancedAdd
#print axioms balanced_conserved
#print axioms atom_discard_still_impossible
#print axioms atom_share_still_impossible
end NaturalPortConservation

namespace BalancedInterpretation
open NaturalPortConservation LinearNumerals DeductionUniformity DeductionUniformity.Ty

def Env (A : Type) : List Ty → Type
  | [] => Unit
  | s::Γ => Val A s × Env A Γ

def join (A : Type) (Γ Δ : List Ty) : Env A Γ → Env A Δ → Env A (Γ++Δ) :=
  match Γ with
  | [] => fun _ ys => ys
  | s::Γ => fun xs ys => (xs.1,join A Γ Δ xs.2 ys)

def cut (A : Type) (Γ Δ : List Ty) : Env A (Γ++Δ) → Env A Γ × Env A Δ :=
  match Γ with
  | [] => fun ys => ((),ys)
  | s::Γ => fun ys =>
    let p := cut A Γ Δ ys.2
    ((ys.1,p.1),p.2)

def swapBack (A : Type) (Γ Δ : List Ty) (s t : Ty) :
    Env A (Γ++t::s::Δ) → Env A (Γ++s::t::Δ) := fun e =>
  let p := cut A Γ (t::s::Δ) e
  join A Γ (s::t::Δ) p.1 (p.2.2.1,p.2.1,p.2.2.2)

def duplicate (A : Type) (Γ Δ : List Ty) (s : Ty) :
    Env A (Γ++s::Δ) → Env A (Γ++s::s::Δ) := fun e =>
  let p := cut A Γ (s::Δ) e
  join A Γ (s::s::Δ) p.1 (p.2.1,p.2.1,p.2.2)

def run (A : Type) {Γ : List Ty} {t : Ty} : BalancedProof Γ t → Env A Γ → Val A t
  | .use _, e => e.1
  | @BalancedProof.lam s t Γ d, e => fun x =>
    run A d (join A Γ [s] e (x,()))
  | @BalancedProof.app s t Γ Δ f x, e =>
    let p := cut A Γ Δ e
    run A f p.1 (run A x p.2)
  | @BalancedProof.exchange s t u Γ Δ d, e =>
    run A d (swapBack A Γ Δ s t e)
  | @BalancedProof.reuse s t Γ Δ _ d, e =>
    run A d (duplicate A Γ Δ s e)

theorem balancedAdd_value (A : Type) (m n : Val A Num) (f : A→A) (x : A) :
    run A balancedAdd () m n f x = m f (n f x) := rfl

#print axioms balancedAdd_value
end BalancedInterpretation

namespace BalancedPositive
open BalancedInterpretation NaturalPortConservation LinearNumerals DeductionUniformity DeductionUniformity.Ty

/-- A lower resource bound with one distinguished successor test. -/
def Probe : (t : Ty) → Nat → Val Nat t → Prop
  | .atom, k, x => k≤(show Nat from x)
  | .arr s t, k, f => ∀ j x, Probe s j x → Probe t (k+j) (f x)

theorem lower {t : Ty} {i j : Nat} {x : Val Nat t} (h : i≤j)
    (P : Probe t j x) : Probe t i x := by
  induction t generalizing i j with
  | atom => exact Nat.le_trans h P
  | arr s t _ ih =>
    intro k a ha
    exact ih (Nat.add_le_add_right h k) (P k a ha)

/-- Environment validity, indexed by its available probe credit. -/
inductive Evidence : {Γ : List Ty} → Env Nat Γ → Nat → Prop where
  | nil : Evidence (Γ:=[]) () 0
  | cons {Γ : List Ty} {s : Ty} {x : Val Nat s} {xs : Env Nat Γ} {r k : Nat} :
      Probe s r x → Evidence xs k → Evidence (Γ:=s::Γ) (x,xs) (r+k)

theorem joined {Γ Δ : List Ty} {e : Env Nat Γ} {d : Env Nat Δ} {k j : Nat}
    (he : Evidence e k) (hd : Evidence d j) :
    Evidence (Γ:=Γ++Δ) (join Nat Γ Δ e d) (k+j) := by
  induction he with
  | nil => simpa only [join,Nat.zero_add] using hd
  | @cons Γ s x xs r k hx hxs ih =>
    change Evidence (Γ:=s::(Γ++Δ)) (x,join Nat Γ Δ xs d) (r+k+j)
    rw [Nat.add_assoc]
    exact .cons hx ih

theorem cutEvidence (Γ Δ : List Ty) (e : Env Nat (Γ++Δ)) (k : Nat)
    (h : Evidence e k) :
    ∃ i j, k=i+j ∧ Evidence (Γ:=Γ) (cut Nat Γ Δ e).1 i ∧
      Evidence (Γ:=Δ) (cut Nat Γ Δ e).2 j := by
  induction Γ generalizing k with
  | nil => exact ⟨0,k,(Nat.zero_add _).symm,.nil,h⟩
  | cons s Γ ih =>
    cases h with
    | @cons _ _ x xs r q hx ht =>
      obtain ⟨i,j,he,hi,hj⟩ := ih xs q ht
      refine ⟨r+i,j,?_,.cons hx hi,hj⟩
      rw [he,Nat.add_assoc]

theorem exchangeEvidence {Γ Δ : List Ty} {s t : Ty} {e : Env Nat (Γ++t::s::Δ)}
    {k : Nat} (h : Evidence e k) : Evidence (swapBack Nat Γ Δ s t e) k := by
  obtain ⟨i,j,he,hi,hj⟩ := cutEvidence Γ (t::s::Δ) e k h
  unfold swapBack
  generalize cutEq : cut Nat Γ (t::s::Δ) e = pp at hi hj ⊢
  rcases pp with ⟨left,right⟩
  rcases right with ⟨v1,vRest⟩
  rcases vRest with ⟨v2,v3⟩
  cases hj with
  | @cons _ _ y ys r b hy hb =>
    cases hb with
    | @cons _ _ x xs s' z hx hz =>
      have hsum : k=i+(s'+(r+z)) := he.trans
        (congrArg (fun w => i+w) (Nat.add_left_comm r s' z))
      rw [hsum]
      exact joined hi (.cons hx (.cons hy hz))

theorem dupEvidence {Γ Δ : List Ty} {s : Ty} {e : Env Nat (Γ++s::Δ)}
    {k : Nat} (h : Evidence e k) :
    ∃ l, k≤l ∧ Evidence (duplicate Nat Γ Δ s e) l := by
  obtain ⟨i,j,he,hi,hj⟩ := cutEvidence Γ (s::Δ) e k h
  unfold duplicate
  generalize cutEq : cut Nat Γ (s::Δ) e = pp at hi hj ⊢
  rcases pp with ⟨left,right⟩
  rcases right with ⟨v1,v2⟩
  cases hj with
  | @cons _ _ x xs r q hx hq =>
    refine ⟨i+(r+(r+q)),?_,joined hi (.cons hx (.cons hx hq))⟩
    rw [he]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left q r) r) i

theorem run_keeps_lower_credit {Γ : List Ty} {t : Ty} (d : BalancedProof Γ t)
    (e : Env Nat Γ) (k : Nat) (h : Evidence e k) :
    Probe t k (BalancedInterpretation.run Nat d e) := by
  induction d generalizing k with
  | use s =>
    cases h with
    | cons hx hnil =>
      cases hnil
      simpa only [BalancedInterpretation.run,Nat.add_zero] using hx
  | @lam s t Γ d ih =>
    intro j x hx
    have hh := joined h (.cons hx .nil)
    rw [Nat.add_zero] at hh
    exact ih _ _ hh
  | @app s t Γ Δ f x hf hx =>
    obtain ⟨i,j,he,hi,hj⟩ := cutEvidence Γ Δ e k h
    rw [he]
    exact hf _ _ hi j _ (hx _ _ hj)
  | @exchange s t u Γ Δ d ih =>
    exact ih _ _ (exchangeEvidence h)
  | @reuse s t Γ Δ _ d ih =>
    obtain ⟨l,hk,hv⟩ := dupEvidence h
    exact lower hk (ih _ _ hv)

theorem closed_cannot_ignore_action (d : BalancedProof [] Num) :
    1≤(show Nat from BalancedInterpretation.run Nat d () Nat.succ (0:Nat)) := by
  have s : Probe Endo 1 Nat.succ := by
    intro k x H
    change 1+k ≤ Nat.succ x
    rw [Nat.add_comm 1 k]
    exact Nat.succ_le_succ H
  exact run_keeps_lower_credit d () 0 .nil 1 Nat.succ s 0 (0:Nat) (Nat.le_refl 0)

#print axioms run_keeps_lower_credit
#print axioms closed_cannot_ignore_action
end BalancedPositive

namespace BalancedPositive
open BalancedInterpretation NaturalPortConservation LinearNumerals DeductionUniformity
  DeductionUniformity.Ty FreeProofAction

def EnvRel {A B : Type} (R : A → B → Prop) :
    (Γ : List Ty) → Env A Γ → Env B Γ → Prop
  | [], _, _ => True
  | s::Γ, x, y => Related R s x.1 y.1 ∧ EnvRel R Γ x.2 y.2

theorem join_rel {A B : Type} {R : A→B→Prop} (Γ Δ : List Ty)
    {x : Env A Γ} {y : Env B Γ} {a : Env A Δ} {b : Env B Δ}
    (h : EnvRel R Γ x y) (k : EnvRel R Δ a b) :
    EnvRel R (Γ++Δ) (join A Γ Δ x a) (join B Γ Δ y b) := by
  induction Γ with
  | nil => exact k
  | cons s Γ ih => exact ⟨h.1,ih h.2⟩

theorem cut_rel {A B : Type} {R : A→B→Prop} (Γ Δ : List Ty)
    {x : Env A (Γ++Δ)} {y : Env B (Γ++Δ)} (h : EnvRel R (Γ++Δ) x y) :
    EnvRel R Γ (cut A Γ Δ x).1 (cut B Γ Δ y).1 ∧
      EnvRel R Δ (cut A Γ Δ x).2 (cut B Γ Δ y).2 := by
  induction Γ with
  | nil => exact ⟨True.intro,h⟩
  | cons s Γ ih =>
    have hh := ih h.2
    exact ⟨⟨h.1,hh.1⟩,hh.2⟩

theorem run_related {A B : Type} {R : A→B→Prop} {Γ : List Ty} {t : Ty}
    (d : BalancedProof Γ t) {x : Env A Γ} {y : Env B Γ} (h : EnvRel R Γ x y) :
    Related R t (BalancedInterpretation.run A d x) (BalancedInterpretation.run B d y) := by
  induction d with
  | use s => exact h.1
  | @lam s t Γ d ih =>
    intro a b hab
    exact ih (join_rel Γ [s] h ⟨hab,True.intro⟩)
  | @app s t Γ Δ f x hf hx =>
    have hr := cut_rel Γ Δ h
    exact hf hr.1 _ _ (hx hr.2)
  | @exchange s t u Γ Δ d ih =>
    have hr := cut_rel Γ (t::s::Δ) h
    exact ih (join_rel Γ (s::t::Δ) hr.1 ⟨hr.2.2.1,hr.2.1,hr.2.2.2⟩)
  | @reuse s t Γ Δ _ d ih =>
    have hr := cut_rel Γ (s::Δ) h
    exact ih (join_rel Γ (s::s::Δ) hr.1 ⟨hr.2.1,hr.2.1,hr.2.2⟩)

def readback (d : BalancedProof [] Num) : Body :=
  BalancedInterpretation.run Body d () Body.app Body.x

theorem denotation_readback (d : BalancedProof [] Num) (A : Type) (f : A→A) (x : A) :
    BalancedInterpretation.run A d () f x = interpret f x (readback d) := by
  let R : Body→A→Prop := fun b a => interpret f x b=a
  have h := run_related (R:=R) d (x:=()) (y:=()) True.intro
  exact (h Body.app f (fun _ _ e => congrArg f e) Body.x x rfl).symm

theorem readback_nonempty (d : BalancedProof [] Num) : readback d ≠ .x := by
  intro h
  have e := denotation_readback d Nat Nat.succ 0
  rw [h] at e
  have hz := closed_cannot_ignore_action d
  change 1 ≤ (show Nat from BalancedInterpretation.run Nat d () Nat.succ (0:Nat)) at hz
  have hn : 1≤(0:Nat) := Nat.le_trans hz (Nat.le_of_eq e)
  exact (by decide : ¬ 1≤(0:Nat)) hn

def once : BalancedProof [] Num :=
  .lam (.lam (BalancedProof.app (Γ:=[Endo]) (Δ:=[Atom]) (.use Endo) (.use Atom)))

def positiveBody : Body → BalancedProof [] Num
  | .x => once
  | .app t => .app (.app balancedAdd once) (positiveBody t)

theorem positiveBody_value (t : Body) (A : Type) (f : A→A) (x : A) :
    BalancedInterpretation.run A (positiveBody t) () f x = interpret f x (.app t) := by
  induction t with
  | x => rfl
  | app t ih =>
    have e := balancedAdd_value A (BalancedInterpretation.run A once ())
      (BalancedInterpretation.run A (positiveBody t) ()) f x
    change BalancedInterpretation.run A (positiveBody (.app t)) () f x =
      f (BalancedInterpretation.run A (positiveBody t) () f x) at e
    rw [e,ih]
    rfl

theorem balanced_exact_positive (d : BalancedProof [] Num) :
    ∃ b : Body, b≠.x ∧
      (∀ (A : Type) (f : A→A) (x : A), BalancedInterpretation.run A d () f x=interpret f x b) ∧
      (∀ c : Body, (∀ (A : Type) (f : A→A) (x : A),
         BalancedInterpretation.run A d () f x=interpret f x c) → c=b) := by
  refine ⟨readback d,readback_nonempty d,denotation_readback d,?_⟩
  intro c hc
  exact (self_interpret c).symm.trans (hc Body Body.app Body.x).symm

#print axioms run_related
#print axioms balanced_exact_positive
#print axioms positiveBody_value
end BalancedPositive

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

namespace MeshJointStep
open DeductionUniformity DeductionUniformity.Ty LinearNumerals
open NaturalPortConservation BalancedInterpretation FreeProofAction

abbrev ReadBoth := Num ~> Num ~> Atom
abbrev Joint := ReadBoth ~> Num ~> Num ~> Atom

private def squareAction : BalancedProof [] (Endo ~> Endo) :=
  .lam (.lam
    (.reuse (Γ := []) (Δ := [Atom]) (s := Endo) rfl
      (.app (Γ := [Endo]) (Δ := [Endo,Atom]) (.use Endo)
        (.app (.use Endo) (.use Atom)))))

/-- Two numeral inputs used once. The only reuse here is a local action. -/
def crossCost : BalancedProof [] (Num ~> Num ~> Num) :=
  .lam (.lam (.lam (.lam
    (.app (Γ := [Num,Num,Endo]) (Δ := [Atom])
      (.app (Γ := [Num]) (Δ := [Num,Endo]) (.use Num)
        (.app (Γ := [Num]) (Δ := [Endo]) (.use Num)
          (.app (Γ := []) (Δ := [Endo]) squareAction (.use Endo))))
      (.use Atom)))))

theorem cross_cost_value (A : Type) (m n : Val A Num) (f : A→A) (x : A) :
    BalancedInterpretation.run A crossCost () m n f x =
    m (n (fun z => f (f z))) x := rfl

private def serve (op : BalancedProof [] (Num ~> Num ~> Num)) :
    BalancedProof [Num,Num] Num :=
  .app (Γ := [Num]) (Δ := [Num])
    (.app (Γ := []) (Δ := [Num]) op (.use Num)) (.use Num)

private def independentBody : BalancedProof [ReadBoth,Num,Num,Num,Num] Atom :=
  .app (Γ := [ReadBoth,Num,Num]) (Δ := [Num,Num])
    (.app (Γ := [ReadBoth]) (Δ := [Num,Num]) (.use ReadBoth) (serve balancedAdd))
    (serve crossCost)

def independentJoint : BalancedProof [] (ReadBoth ~> Num ~> Num ~> Num ~> Num ~> Atom) :=
  .lam (.lam (.lam (.lam (.lam independentBody))))

/-- The same two input numerals are sent to the two branches with two
    local Num reuses. State addition and cost each use one local Endo reuse. -/
def sameInputJoint : BalancedProof [] Joint :=
  .lam (.lam (.lam
    (.reuse (Γ := [ReadBoth,Num]) (Δ := []) (s := Num) rfl
      (.reuse (Γ := [ReadBoth]) (Δ := [Num,Num]) (s := Num) rfl
        (.exchange (Γ := [ReadBoth,Num]) (Δ := [Num]) (s := Num) (t := Num)
          independentBody)))))

theorem independent_joint_value (A : Type) (k : Val A ReadBoth)
    (m₁ n₁ m₂ n₂ : Val A Num) :
    BalancedInterpretation.run A independentJoint () k m₁ n₁ m₂ n₂ =
    k (fun f x => m₁ f (n₁ f x)) (fun f x => m₂ (n₂ (fun z => f (f z))) x) := rfl

theorem same_input_joint_value (A : Type) (k : Val A ReadBoth) (m n : Val A Num) :
    BalancedInterpretation.run A sameInputJoint () k m n =
    k (fun f x => m f (n f x)) (fun f x => m (n (fun z => f (f z))) x) := rfl

def enactNum (A : Type) (t : Body) : Val A Num := fun f x => interpret f x t

/-- The two channel denotations are proved pointwise (no funext).
    The body carrier itself is enough; Nat is not the object carrier. -/
theorem body_channels (A : Type) (m n : Body) (f g : A→A) (x y : A) :
    (enactNum A m f (enactNum A n f x),
     enactNum A m (enactNum A n (fun z => g (g z))) y) =
    (interpret f x (splice m n),
     interpret g y (substituteArrow m (substituteArrow n double))) := by
  apply Prod.ext
  · exact (interpret_splice f x m n).symm
  · have he := interpret_substitute g y m (substituteArrow n double)
    refine Eq.trans ?_ he.symm
    change interpret (fun z => interpret (fun r => g (g r)) z n) y m =
      interpret (fun z => interpret g z (substituteArrow n double)) y m
    exact interpret_congr (fun z => (interpret_substitute g z n double).symm) y m

def StandardJoint (run : (A : Type) → Val A Joint) : Prop :=
  ∀ (A : Type) (k : Val A ReadBoth) (m n : Val A Num),
    run A k m n = k (fun f x => m f (n f x)) (fun f x => m (n (fun z => f (f z))) x)

def inspectBoth (f : Nat → Nat) : Val Nat ReadBoth :=
  fun a b => a f (b f (0:Nat))

private theorem inspect_allowance : AffineNumerals.Allowance ReadBoth 2
    (inspectBoth (fun x => x)) (inspectBoth Nat.succ) := by
  intro r a a' ha q b b' hb
  let e := AffineNumerals.identity_to_step
  have h := hb 1 (fun x => x) Nat.succ e 0 (0:Nat) (0:Nat) ⟨Nat.le_refl _,Nat.le_refl _⟩
  have k := ha 1 (fun x => x) Nat.succ e _ _ _ h
  change AffineNumerals.Allowance Atom (2+r+q)
    (a (fun x => x) (b (fun x => x) (0:Nat)))
    (a' Nat.succ (b' Nat.succ (0:Nat)))
  rw [show 2+r+q=(r+1)+(q+1+0) by omega]
  exact k

/-- The obstruction uses a continuation that tests both channels,
    not an affine projection that silently discards one of them. -/
theorem no_affine_joint (p : AffineNumerals.Core Joint) :
    ¬ StandardJoint (fun A => AffineNumerals.eval A p) := by
  intro exactOut
  have hf := AffineNumerals.affine_allowance p
    2 (inspectBoth (fun x => x)) (inspectBoth Nat.succ) inspect_allowance
    0 (AffineNumerals.onceA Nat) (AffineNumerals.onceA Nat) AffineNumerals.once_allowance
    0 (AffineNumerals.onceA Nat) (AffineNumerals.onceA Nat) AffineNumerals.once_allowance
  change AffineNumerals.Allowance Atom (0+2+0+0) _ _ at hf
  have e₀ := exactOut Nat (inspectBoth (fun x => x)) (AffineNumerals.onceA Nat) (AffineNumerals.onceA Nat)
  have e₁ := exactOut Nat (inspectBoth Nat.succ) (AffineNumerals.onceA Nat) (AffineNumerals.onceA Nat)
  dsimp only at e₀ e₁
  rw [e₀,e₁] at hf
  change (0:Nat)≤4 ∧ 4≤2 at hf
  exact (by decide : ¬4≤2) hf.2

theorem local_joint_exact :
    StandardJoint (fun A => BalancedInterpretation.run A sameInputJoint ()) :=
  same_input_joint_value

#print axioms cross_cost_value
#print axioms independent_joint_value
#print axioms same_input_joint_value
#print axioms body_channels
#print axioms no_affine_joint
#print axioms local_joint_exact
end MeshJointStep
