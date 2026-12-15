import MasonClauseAssociateSupport1740
set_option autoImplicit false
namespace CoefficientPole.MasonExpressionSubstitution
open MasonFiniteLattice (Row EqCoeff)
open MasonExpressionNF (Expr Clauses merge dnf cnf eval)
open MasonClauseAssociateSupport (RowClass RowCover ClauseCover)
open MasonClauseClasses (DMatch CMatch)
open MasonClausePrune (mapped_mem)
open MasonIntegralGcdTotal (associate alias trans)
open MasonTotalLcmAlgebra (equivalent)
open MasonFiniteDistributivity (gcd_recode)

theorem row_refl (X : List Row) : RowCover X X :=
  fun p H=>⟨p,H,fun _=>rfl⟩

theorem clause_refl (X : Clauses) : ClauseCover X X :=
  fun p H=>⟨p,H,row_refl p,row_refl p⟩

theorem row_append {A B C D : List Row} (L : RowCover A C) (R : RowCover B D) :
    RowCover (A++B) (C++D) := by
  intro p H
  cases List.mem_append.mp H with
  | inl H =>
    obtain ⟨q,J,E⟩ := L p H
    exact ⟨q,List.mem_append.mpr (.inl J),E⟩
  | inr H =>
    obtain ⟨q,J,E⟩ := R p H
    exact ⟨q,List.mem_append.mpr (.inr J),E⟩

theorem clause_append {A B C D : Clauses} (L : ClauseCover A C) (R : ClauseCover B D) :
    ClauseCover (A++B) (C++D) := by
  intro p H
  cases List.mem_append.mp H with
  | inl H =>
    obtain ⟨q,J,E,F⟩ := L p H
    exact ⟨q,List.mem_append.mpr (.inl J),E,F⟩
  | inr H =>
    obtain ⟨q,J,E,F⟩ := R p H
    exact ⟨q,List.mem_append.mpr (.inr J),E,F⟩

private theorem flatten_mem {a : Type} (X : List (List a)) (y : a) :
    y∈X.flatten ↔ ∃ xs,xs∈X ∧ y∈xs := by
  induction X with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨_,H,_⟩; cases H
  | cons xs X ih =>
    change y∈xs++X.flatten ↔ _
    constructor
    · intro H
      cases List.mem_append.mp H with
      | inl M => exact ⟨xs,.head _,M⟩
      | inr M =>
        obtain ⟨ts,T,E⟩ := ih.mp M
        exact ⟨ts,.tail _ T,E⟩
    · intro ⟨ts,H,M⟩
      cases H with
      | head => exact List.mem_append.mpr (.inl M)
      | tail _ H => exact List.mem_append.mpr (.inr (ih.mpr ⟨ts,H,M⟩))

theorem merge_mem (X Y : Clauses) (v : List Row) :
    v∈merge X Y ↔ ∃ a,a∈X ∧ ∃ b,b∈Y ∧ v=a++b := by
  unfold merge
  constructor
  · intro H
    obtain ⟨block,J,K⟩ := (flatten_mem _ _).mp H
    obtain ⟨a,A,E⟩ := (mapped_mem _ _ _).mp J
    rw [E] at K
    obtain ⟨b,B,F⟩ := (mapped_mem _ _ _).mp K
    exact ⟨a,A,b,B,F⟩
  · intro ⟨a,A,b,B,F⟩
    exact (flatten_mem _ _).mpr ⟨Y.map (a++·),(mapped_mem _ _ _).mpr ⟨a,A,rfl⟩,
      (mapped_mem _ _ _).mpr ⟨b,B,F⟩⟩

theorem clause_merge {A B C D : Clauses} (L : ClauseCover A C) (R : ClauseCover B D) :
    ClauseCover (merge A B) (merge C D) := by
  intro v H
  obtain ⟨a,Aa,b,Bb,E⟩ := (merge_mem A B v).mp H
  obtain ⟨c,Cc,U,V⟩ := L a Aa
  obtain ⟨d,Dd,W,Z⟩ := R b Bb
  let N := (merge_mem C D (c++d)).mpr ⟨c,Cc,d,Dd,rfl⟩
  exact ⟨c++d,N,E.symm ▸ row_append U W,E.symm ▸ row_append V Z⟩

/-- A local atom change may alter raw signs and zero-padding independently.
    Tree shape and constant positions are preserved in this relation. -/
inductive Subst : Expr→Expr→Prop where
  | atom {p q : Row} : RowClass p q → Subst (.atom p) (.atom q)
  | bottom : Subst .bottom .bottom
  | top : Subst .top .top
  | meet {A B C D : Expr} : Subst A C → Subst B D → Subst (.meet A B) (.meet C D)
  | join {A B C D : Expr} : Subst A C → Subst B D → Subst (.join A B) (.join C D)

theorem row_class_of_alias {p q : Row} (H : EqCoeff p q) : RowClass p q := by
  let A := associate p
  let B := associate q
  exact equivalent (MasonTotalGcdAlgebra.associate_normalized p) (MasonTotalGcdAlgebra.associate_normalized q)
    (trans A.backward (trans (alias (fun k=>(H k).symm)) B.forward))
    (trans B.backward (trans (alias H) A.forward))

theorem flip {A B : Expr} (S : Subst A B) : Subst B A := by
  induction S with
  | atom H => exact .atom (fun k=>(H k).symm)
  | bottom => exact .bottom
  | top => exact .top
  | meet _ _ x y => exact .meet x y
  | join _ _ x y => exact .join x y

private theorem singleCover {p q : Row} (E : RowClass p q) :
    ClauseCover [[p]] [[q]] := by
  intro a J
  cases J with
  | head =>
    refine ⟨[q],.head _,?_,?_⟩
    · intro z M
      cases M with
      | head => exact ⟨q,.head _,E⟩
      | tail _ M => cases M
    · intro z M
      cases M with
      | head => exact ⟨p,.head _,fun k=>(E k).symm⟩
      | tail _ M => cases M
  | tail _ J => cases J

theorem dCover {A B : Expr} (S : Subst A B) : ClauseCover (dnf A) (dnf B) := by
  induction S with
  | atom H => exact singleCover H
  | bottom => exact clause_refl _
  | top => exact clause_refl _
  | meet _ _ x y => exact clause_merge x y
  | join _ _ x y => exact clause_append x y

theorem cCover {A B : Expr} (S : Subst A B) : ClauseCover (cnf A) (cnf B) := by
  induction S with
  | atom H => exact singleCover H
  | bottom => exact clause_refl _
  | top => exact clause_refl _
  | meet _ _ x y => exact clause_append x y
  | join _ _ x y => exact clause_merge x y

theorem exact_eval {A B : Expr} (S : Subst A B) : EqCoeff (eval A) (eval B) := by
  induction S with
  | atom H => exact H
  | bottom => exact fun _=>rfl
  | top => exact fun _=>rfl
  | meet _ _ x y => exact gcd_recode x y
  | join _ _ x y => exact MasonTotalLcmAlgebra.recode x y

theorem dUnique {A B : Expr} (S : Subst A B) (a : List Row) (P : a∈MasonClauseAntichain.pruneD (dnf A)) :
    ∃ b,b∈MasonClauseAntichain.pruneD (dnf B) ∧ DMatch a b ∧
      ∀ c,c∈MasonClauseAntichain.pruneD (dnf B) → DMatch a c → b=c :=
  MasonClauseAssociateSupport.dUnique (dCover S) (dCover (flip S)) a P

theorem cUnique {A B : Expr} (S : Subst A B) (a : List Row) (P : a∈MasonClauseAntichain.pruneC (cnf A)) :
    ∃ b,b∈MasonClauseAntichain.pruneC (cnf B) ∧ CMatch a b ∧
      ∀ c,c∈MasonClauseAntichain.pruneC (cnf B) → CMatch a c → b=c :=
  MasonClauseAssociateSupport.cUnique (cCover S) (cCover (flip S)) a P

#print axioms merge_mem
#print axioms clause_merge
#print axioms row_class_of_alias
#print axioms dCover
#print axioms cCover
#print axioms exact_eval
#print axioms dUnique
#print axioms cUnique
end CoefficientPole.MasonExpressionSubstitution
