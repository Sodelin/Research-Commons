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

namespace AtomicEndofunctionReuse
open DeductionUniformity DeductionUniformity.Ty
open FreeProofAction

abbrev EF : Ty := atom ~> atom

/-- Same exact-use grammar, with one extra contraction rule whose type is
    literally A→A. No scheme for all balanced formulas. -/
inductive Rather : List Ty → Ty → Type where
  | use (s : Ty) : Rather [s] s
  | lam {s t : Ty} {Γ : List Ty} : Rather (Γ ++ [s]) t → Rather Γ (s ~> t)
  | app {s t : Ty} {Γ Δ : List Ty} : Rather Γ (s ~> t) → Rather Δ s → Rather (Γ ++ Δ) t
  | exchange {s t u : Ty} {Γ Δ : List Ty} :
      Rather (Γ ++ (s :: t :: Δ)) u → Rather (Γ ++ (t :: s :: Δ)) u
  | contractEF {u : Ty} {Γ Δ : List Ty} :
      Rather (Γ ++ (EF :: EF :: Δ)) u → Rather (Γ ++ (EF :: Δ)) u

def old : {Γ : List Ty} → {t : Ty} →
    CompositionConservativity.Linear Γ t → Rather Γ t
  | _, _, .use t => .use t
  | _, _, .lam t => .lam (old t)
  | _, _, .app f x => .app (old f) (old x)
  | _, _, .exchange d => .exchange (old d)

open NaturalPortConservation

private theorem detachUnit (a b z : Nat) :
    (a+(1+(1+b)))+z = 1+((a+(1+b))+z) :=
  (congrArg (fun x => x+z) (Nat.add_left_comm a 1 (1+b))).trans (Nat.add_assoc _ _ _)

theorem localized_conserved {Γ : List Ty} {s : Ty} (d : Rather Γ s) :
    (measure Γ).2 + (grade s).1 = (measure Γ).1 + (grade s).2 := by
  induction d with
  | use s =>
    exact conserved (CompositionConservativity.Linear.use s)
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
  | @contractEF u Γ Δ d ih =>
    rw [measure_append] at ih ⊢
    change
      ((measure Γ).2+(1+(1+(measure Δ).2)))+(grade u).1 =
      ((measure Γ).1+(1+(1+(measure Δ).1)))+(grade u).2 at ih
    change
      ((measure Γ).2+(1+(measure Δ).2))+(grade u).1 =
      ((measure Γ).1+(1+(measure Δ).1))+(grade u).2
    exact cancelLeft 1 _ _ ((detachUnit _ _ _).symm.trans (ih.trans (detachUnit _ _ _)))

theorem still_no_K : ¬ Nonempty (Rather [] (atom ~> atom ~> atom)) := by
  rintro ⟨d⟩
  have h := localized_conserved d
  change (2 : Nat)=1 at h
  exact (by decide : (2 : Nat)≠1) h

theorem still_no_S :
    ¬ Nonempty (Rather [] ((atom ~> atom ~> atom) ~> (atom ~> atom) ~> atom ~> atom)) := by
  rintro ⟨d⟩
  have h := localized_conserved d
  change (3 : Nat)=4 at h
  exact (by decide : (3 : Nat)≠4) h

/-- Metered normal derivation of a unary action word. The atom is used
    exactly once. Reuse can never create a first copy of f. -/
inductive Trace : Nat → Nat → Body → Type where
  | input : Trace 0 0 .x
  | applyF {n c u} : Trace n c u → Trace (n+1) c (.app u)
  | shareF {n c u} : Trace (n+2) c u → Trace (n+1) (c+1) u

def length : Body → Nat
  | .x => 0
  | .app u => length u+1

def context : Nat → List Ty
  | 0 => [atom]
  | n+1 => EF :: context n

def toRuleProof : {n c : Nat} → {u : Body} → Trace n c u → Rather (context n) atom
  | _, _, _, .input => .use atom
  | _, _, _, @Trace.applyF n c u p =>
      .app (Γ := [EF]) (Δ := context n) (.use EF) (toRuleProof p)
  | _, _, _, @Trace.shareF n c u p =>
      .contractEF (Γ := []) (Δ := context n) (toRuleProof p)

def close {c : Nat} {u : Body} (d : Trace 1 c u) :
    Rather [] (EF ~> atom ~> atom) :=
  .lam (.lam (toRuleProof d))

theorem stock_equation {n c : Nat} {u : Body} (d : Trace n c u) :
    length u = n+c := by
  induction d with
  | input => rfl
  | @applyF n c u d ih =>
    exact (congrArg (fun q => q+1) ih).trans (Nat.add_right_comm _ _ _)
  | @shareF n c u d ih =>
    calc
      length u = (n+2)+c := ih
      _ = ((n+1)+1)+c := rfl
      _ = ((n+1)+c)+1 := Nat.add_right_comm _ _ _
      _ = (n+1)+(c+1) := Nat.add_assoc _ _ _

theorem zero_stock {c : Nat} {u : Body} (d : Trace 0 c u) : c=0 := by
  cases d
  rfl

def all_slots : (u : Body) → Trace (length u) 0 u
  | .x => .input
  | .app u => .applyF (all_slots u)

def contractExactly (k c : Nat) {u : Body} (d : Trace (k+1+c) 0 u) : Trace (k+1) c u := by
  induction c generalizing k with
  | zero => exact d
  | succ c ih =>
    have h : (k+1)+(c+1) = ((k+1)+1)+c :=
      (Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ _)
    exact .shareF (ih (k+1) (h ▸ d))

theorem exact_trace {n c : Nat} {u : Body} :
    Nonempty (Trace n c u) ↔ length u = n+c ∧ (n=0 → c=0) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨stock_equation d, fun hn => zero_stock (hn ▸ d)⟩
  · rintro ⟨hh,hz⟩
    cases n with
    | zero =>
      have hc := hz rfl
      cases hc
      exact ⟨Eq.mp (congrArg (fun s => Trace s 0 u) hh) (all_slots u)⟩
    | succ k =>
      exact ⟨contractExactly k c (hh ▸ all_slots u)⟩

theorem exactly_m_for_one (u : Body) (m : Nat) :
    Nonempty (Trace 1 m u) ↔ length u = 1+m :=
  ⟨fun ⟨d⟩ => stock_equation d, fun h =>
    (exact_trace).2 ⟨h, fun impossible => nomatch impossible⟩⟩

theorem two_costs_one : Nonempty (Trace 1 1 FreeProofAction.double) :=
  (exactly_m_for_one _ _).2 rfl

theorem not_zero_cost_for_two : ¬ Nonempty (Trace 1 0 FreeProofAction.double) := by
  intro h
  have h' := (exactly_m_for_one _ _).1 h
  exact (by decide : (2 : Nat) ≠ 1) h'

def one_rule : Rather [] (EF ~> atom ~> atom) :=
  close (.applyF .input)

def two_rule : Rather [] (EF ~> atom ~> atom) :=
  close (.shareF (.applyF (.applyF .input)))

#print axioms localized_conserved
#print axioms still_no_K
#print axioms still_no_S
#print axioms exact_trace
#print axioms exactly_m_for_one
#print axioms two_rule
#print axioms not_zero_cost_for_two
end AtomicEndofunctionReuse


namespace AtomicEndofunctionReuse
open DeductionUniformity DeductionUniformity.Ty
open CompositionConservativity

private theorem appendUnit {A : Type} : (xs : List A) → xs++[] = xs
  | [] => rfl
  | a::as => congrArg (List.cons a) (appendUnit as)

private theorem appendAssoc {A : Type} :
    (xs ys zs : List A) → (xs++ys)++zs = xs++(ys++zs)
  | [],_,_ => rfl
  | a::as,ys,zs => congrArg (List.cons a) (appendAssoc as ys zs)

private def recast {Γ Δ : List Ty} {t : Ty} (e : Γ=Δ) (d : Linear Γ t) :
    Linear Δ t := Eq.mp (congrArg (fun l => Linear l t) e) d

/-- Exchange one specified assumption to the last position. No resource
    is discarded in this operation. -/
def moveTail (Γ : List Ty) (a : Ty) (Δ : List Ty) {t : Ty}
    (d : Linear (Γ ++ (a :: Δ)) t) :
    Linear ((Γ ++ Δ) ++ [a]) t :=
  match Δ with
  | [] => recast (congrArg (fun xs => xs++[a]) (appendUnit Γ).symm) d
  | b :: Δ =>
    let exchanged : Linear (Γ ++ (b :: a :: Δ)) t := .exchange d
    let under : Linear ((Γ ++ [b]) ++ (a :: Δ)) t :=
      recast (appendAssoc Γ [b] (a::Δ)).symm exchanged
    let moved := moveTail (Γ++[b]) a Δ under
    recast (congrArg (fun xs => xs++[a]) (appendAssoc Γ [b] Δ)) moved
  termination_by structural Δ

/-- A selected assumption can be resolved by a supplied closed proof of
    its type. The untouched context's order is preserved. -/
def fillClosed {a t : Ty} (Γ Δ : List Ty)
    (c : Linear [] a) (d : Linear (Γ ++ (a :: Δ)) t) :
    Linear (Γ ++ Δ) t :=
  let h : Linear ((Γ ++ Δ) ++ []) t := .app (.lam (moveTail Γ a Δ d)) c
  recast (appendUnit _) h

def idEF : Linear [] EF := .lam (.use atom)

def contractByClosed {a t : Ty} (Γ Δ : List Ty)
    (c : Linear [] a) (d : Linear (Γ ++ (a :: a :: Δ)) t) :
    Linear (Γ ++ (a :: Δ)) t :=
  let h : Linear ((Γ ++ [a]) ++ (a :: Δ)) t :=
    recast (appendAssoc Γ [a] (a::Δ)).symm d
  recast (appendAssoc Γ [a] Δ) (fillClosed (Γ ++ [a]) Δ c h)

/-- Rule-by-rule erasure; this preserves judgment and original leaves but
    is deliberately not a semantics-preserving translation. -/
def remove : {Γ : List Ty} → {t : Ty} → Rather Γ t → Linear Γ t
  | _, _, .use s => .use s
  | _, _, .lam p => .lam (remove p)
  | _, _, .app f x => .app (remove f) (remove x)
  | _, _, .exchange d => .exchange (remove d)
  | _, _, @Rather.contractEF _ Γ Δ d =>
      contractByClosed Γ Δ idEF (remove d)

theorem remove_old {Γ : List Ty} {t : Ty} (d : Linear Γ t) : remove (old d) = d := by
  induction d with
  | use => rfl
  | lam _ ih => exact congrArg Linear.lam ih
  | app _ _ hf hx =>
    exact (congrArg (fun f => Linear.app f (remove (old _))) hf).trans
      (congrArg (Linear.app _) hx)
  | exchange _ ih => exact congrArg Linear.exchange ih

theorem open_judgment_conservative (Γ : List Ty) (t : Ty) :
    Nonempty (Rather Γ t) ↔ Nonempty (Linear Γ t) :=
  ⟨fun ⟨d⟩ => ⟨remove d⟩, fun ⟨d⟩ => ⟨old d⟩⟩

#print axioms fillClosed
#print axioms contractByClosed
#print axioms remove_old
#print axioms open_judgment_conservative
end AtomicEndofunctionReuse


namespace AtomicEndofunctionReuse
open DeductionUniformity DeductionUniformity.Ty
open CompositionConservativity

def Env (A : Type) : List Ty → Type
  | [] => Unit
  | s::Γ => Val A s × Env A Γ

def pack (A : Type) (Γ Δ : List Ty) :
    Env A Γ → Env A Δ → Env A (Γ ++ Δ) :=
  match Γ with
  | [] => fun _ y => y
  | _::Γ => fun x y => (x.1, pack A Γ Δ x.2 y)

def cut (A : Type) (Γ Δ : List Ty) :
    Env A (Γ ++ Δ) → Env A Γ × Env A Δ :=
  match Γ with
  | [] => fun e => ((),e)
  | _::Γ => fun e => let (l,r) := cut A Γ Δ e.2; ((e.1,l),r)

def envSwap (A : Type) (Γ Δ : List Ty) (s t : Ty)
    (e : Env A (Γ ++ (t :: s :: Δ))) :
    Env A (Γ ++ (s :: t :: Δ)) :=
  let (l, r) := cut A Γ (t::s::Δ) e
  pack A Γ (s::t::Δ) l (r.2.1, (r.1, r.2.2))

def envDup (A : Type) (Γ Δ : List Ty)
    (e : Env A (Γ ++ (EF :: Δ))) :
    Env A (Γ ++ (EF :: EF :: Δ)) :=
  let (l, r) := cut A Γ (EF::Δ) e
  pack A Γ (EF::EF::Δ) l (r.1, (r.1, r.2))

def evalLinear (A : Type) : {Γ : List Ty} → {t : Ty} → Linear Γ t → Env A Γ → Val A t
  | _, _, .use _, e => e.1
  | _, _, @Linear.lam s t Γ d, e => fun x => evalLinear A d (pack A Γ [s] e (x, ()))
  | _, _, @Linear.app _s t Γ Δ d f, e =>
    let (l,r) := cut A Γ Δ e
    evalLinear A d l (evalLinear A f r)
  | _, _, @Linear.exchange s t _ Γ Δ d, e => evalLinear A d (envSwap A Γ Δ s t e)

def evalRather (A : Type) : {Γ : List Ty} → {t : Ty} → Rather Γ t → Env A Γ → Val A t
  | _, _, .use _, e => e.1
  | _, _, @Rather.lam s t Γ d, e => fun x => evalRather A d (pack A Γ [s] e (x, ()))
  | _, _, @Rather.app _s t Γ Δ d f, e =>
    let (l,r) := cut A Γ Δ e
    evalRather A d l (evalRather A f r)
  | _, _, @Rather.exchange s t _ Γ Δ d, e => evalRather A d (envSwap A Γ Δ s t e)
  | _, _, @Rather.contractEF _ Γ Δ d, e => evalRather A d (envDup A Γ Δ e)

theorem duplicate_keeps_action (A : Type) (f : A → A) (x : A) :
    evalRather A two_rule () f x = f (f x) := rfl

theorem translation_substitutes_identity (A : Type) (f : A → A) (x : A) :
    evalLinear A (remove two_rule) () f x = f x := rfl

theorem not_operationally_faithful :
    evalLinear Nat (remove two_rule) () Nat.succ (0 : Nat) ≠
      evalRather Nat two_rule () Nat.succ (0 : Nat) := by
  rw [translation_substitutes_identity, duplicate_keeps_action]
  exact (by decide : (1 : Nat) ≠ 2)

#print axioms duplicate_keeps_action
#print axioms translation_substitutes_identity
#print axioms not_operationally_faithful
end AtomicEndofunctionReuse
