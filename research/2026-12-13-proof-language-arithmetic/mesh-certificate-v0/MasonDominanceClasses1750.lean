import MasonExpressionRewire1745
set_option autoImplicit false
namespace CoefficientPole.MasonDominanceClasses
open MasonAntichain (select Transitive)
open MasonClassOrder (Covers)

abbrev DomCovers {a : Type} (le : a→a→Bool) (X Y : List a) :=
  ∀ p,p∈X → ∃ q,q∈Y ∧ le p q=true

/-- Source clauses need not share all coefficient classes. Mutual domination
    cover is sufficient for exact equality of retained maximal classes. -/
theorem selected_dom {a : Type} [DecidableEq a] (le : a→a→Bool)
    (T : Transitive le) (F : ∀ p,le p p=true) {X Y : List a}
    (L : DomCovers le X Y) (R : DomCovers le Y X) : Covers le (select le X) (select le Y) := by
  intro p P
  obtain ⟨q,Q,A⟩ := L p (MasonAntichain.subset le X p P)
  obtain ⟨r,S,C⟩ := MasonAntichain.cover le T Y q Q
  have U : le q r=true := by
    cases C with
    | inl eq => exact eq ▸ F q
    | inr eq => exact eq
  have V := T A U
  obtain ⟨s,J,D⟩ := R r (MasonAntichain.subset le Y r S)
  have back := MasonMaximalClasses.maximal_retained le T X P s J (T V D)
  exact ⟨r,S,V,T D back⟩

theorem selected_iff {a : Type} [DecidableEq a] (le : a→a→Bool)
    (T : Transitive le) (F : ∀ p,le p p=true) {X Y : List a}
    (L : DomCovers le X Y) (R : DomCovers le Y X) :
    Covers le (select le X) (select le Y) ∧ Covers le (select le Y) (select le X) :=
  ⟨selected_dom le T F L R,selected_dom le T F R L⟩
#print axioms selected_dom
#print axioms selected_iff
end CoefficientPole.MasonDominanceClasses

namespace CoefficientPole.MasonBooleanClauseSemantics
open MasonFiniteLattice (Row gcd_exact lcm_exact)
open MasonFiniteDistributivity (gcdf lcmf)
open MasonIntegralDecision (check_exact)
open MasonIntegralGcdTotal (alias)
open MasonIntegralBoundary (Integral)
open MasonClauseAntichain (ddrop cdrop pruneD pruneC check_trans)
open MasonClauseClasses (DMatch CMatch d_class c_class check_refl)
open MasonDominanceClasses (DomCovers selected_dom)
open MasonExpressionNF (Clauses)

def din (t : Row→Bool) (A : Clauses) : Bool := A.any (fun xs=>xs.all t)
def cin (t : Row→Bool) (A : Clauses) : Bool := A.all (fun xs=>xs.any t)

abbrev Subset (A B : List Row) := ∀ x,x∈A → x∈B
abbrev Subsumes (A B : Clauses) := ∀ a,a∈A → ∃ b,b∈B ∧ Subset b a

theorem anyTrue {a : Type} (f : a→Bool) (xs : List a) :
    xs.any f=true ↔ ∃ x,x∈xs ∧ f x=true := by
  induction xs with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨_,H,_⟩; cases H
  | cons p ps ih =>
    constructor
    · intro H
      cases E : f p with
      | true => exact ⟨p,.head _,E⟩
      | false =>
        rw [List.any_cons,E] at H
        obtain ⟨q,J,F⟩ := ih.mp H
        exact ⟨q,.tail _ J,F⟩
    · intro ⟨q,J,F⟩
      cases J with
      | head => rw [List.any_cons,F]; rfl
      | tail _ J =>
        have h := ih.mpr ⟨q,J,F⟩
        rw [List.any_cons,h]
        cases f p <;> rfl

theorem allTrue {a : Type} (f : a→Bool) (xs : List a) :
    xs.all f=true ↔ ∀ x,x∈xs → f x=true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ H; cases H
    · intro _; rfl
  | cons p ps ih =>
    constructor
    · intro H q J
      have U := Bool.and_eq_true_iff.mp H
      cases J with
      | head => exact U.1
      | tail _ J => exact ih.mp U.2 q J
    · intro H
      exact Bool.and_eq_true_iff.mpr ⟨H p (.head _),ih.mpr (fun q J=>H q (.tail _ J))⟩

theorem allFalse {a : Type} (f : a→Bool) (xs : List a) :
    xs.all f=false ↔ ∃ x,x∈xs ∧ ¬f x=true := by
  induction xs with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨_,H,_⟩; cases H
  | cons p ps ih =>
    constructor
    · intro H
      cases E : f p with
      | false => exact ⟨p,.head _,fun h=>by cases E.symm.trans h⟩
      | true =>
        rw [List.all_cons,E] at H
        obtain ⟨q,J,F⟩ := ih.mp H
        exact ⟨q,.tail _ J,F⟩
    · intro ⟨q,J,F⟩
      cases J with
      | head =>
        cases E : f p with
        | false => rw [List.all_cons,E]; rfl
        | true => exact False.elim (F E)
      | tail _ J =>
        have H := ih.mpr ⟨q,J,F⟩
        rw [List.all_cons,H]
        cases f p <;> rfl

theorem dBoolean_subsumes {A B : Clauses} (H : ∀ t,din t A=din t B) : Subsumes A B := by
  intro a I
  let t (x : Row) := decide (x∈a)
  have K : din t A=true := (anyTrue _ _).mpr ⟨a,I,(allTrue _ _).mpr (fun x X=>decide_eq_true X)⟩
  obtain ⟨b,J,E⟩ := (anyTrue _ _).mp ((H t).symm.trans K)
  exact ⟨b,J,fun x M=>of_decide_eq_true ((allTrue _ _).mp E x M)⟩

theorem cBoolean_subsumes {A B : Clauses} (H : ∀ t,cin t A=cin t B) : Subsumes A B := by
  intro a I
  let t (x : Row) := decide (x∉a)
  have h : ¬a.any t=true := by
    intro G
    obtain ⟨x,M,F⟩ := (anyTrue _ _).mp G
    exact (of_decide_eq_true F) M
  have K : cin t A=false := (allFalse _ _).mpr ⟨a,I,h⟩
  obtain ⟨b,J,E⟩ := (allFalse _ _).mp ((H t).symm.trans K)
  refine ⟨b,J,fun x M=>?_⟩
  cases U : decide (x∈a) with
  | true => exact of_decide_eq_true U
  | false => exact False.elim (E ((anyTrue _ _).mpr ⟨x,M,decide_eq_true (of_decide_eq_false U)⟩))

theorem dsub_dom {A B : Clauses} (H : Subsumes A B) : DomCovers ddrop A B := by
  intro a I
  obtain ⟨b,J,E⟩ := H a I
  refine ⟨b,J,(check_exact _ _).mpr ?_⟩
  exact (gcd_exact b (gcdf a)).mpr
    (fun x M=>(gcd_exact a _).mp ⟨alias (fun _=>rfl)⟩ x (E x M))

theorem csub_dom {A B : Clauses} (H : Subsumes A B) : DomCovers cdrop A B := by
  intro a I
  obtain ⟨b,J,E⟩ := H a I
  refine ⟨b,J,(check_exact _ _).mpr ?_⟩
  exact (lcm_exact b (lcmf a)).mpr
    (fun x M=>(lcm_exact a _).mp ⟨alias (fun _=>rfl)⟩ x (E x M))

/-- Clause truth functions over independent atom IDs are sufficient for
    exact max-class invariance of evaluated integer-polynomial DNF. -/
theorem dBoolean_unique {A B : Clauses} (H : ∀ t,din t A=din t B)
    (a : List Row) (P : a∈pruneD A) :
    ∃ b,b∈pruneD B ∧ DMatch a b ∧ ∀ c,c∈pruneD B → DMatch a c → b=c := by
  let T : MasonAntichain.Transitive ddrop := fun L R=>check_trans L R
  obtain ⟨b,I,E⟩ := selected_dom ddrop T (fun q=>check_refl (gcdf q))
    (dsub_dom (dBoolean_subsumes H)) (dsub_dom (dBoolean_subsumes (fun t=>(H t).symm))) a P
  exact ⟨b,I,(d_class a b).mp E,fun c C J=>
    MasonClassOrder.selected_unique ddrop T I C E ((d_class a c).mpr J)⟩

theorem cBoolean_unique {A B : Clauses} (H : ∀ t,cin t A=cin t B)
    (a : List Row) (P : a∈pruneC A) :
    ∃ b,b∈pruneC B ∧ CMatch a b ∧ ∀ c,c∈pruneC B → CMatch a c → b=c := by
  let T : MasonAntichain.Transitive cdrop := fun L R=>check_trans R L
  obtain ⟨b,I,E⟩ := selected_dom cdrop T (fun q=>check_refl (lcmf q))
    (csub_dom (cBoolean_subsumes H)) (csub_dom (cBoolean_subsumes (fun t=>(H t).symm))) a P
  exact ⟨b,I,(c_class a b).mp E,fun c C J=>
    MasonClassOrder.selected_unique cdrop T I C E ((c_class a c).mpr J)⟩

#print axioms dBoolean_subsumes
#print axioms cBoolean_subsumes
#print axioms dBoolean_unique
#print axioms cBoolean_unique
end CoefficientPole.MasonBooleanClauseSemantics
