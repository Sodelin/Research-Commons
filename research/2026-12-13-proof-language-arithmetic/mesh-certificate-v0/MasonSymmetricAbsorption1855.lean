import MasonRecursiveAbsorption1845
import MasonExpressionNFFixture1725
set_option autoImplicit false
namespace CoefficientPole.MasonSymmetricAbsorption
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf)
open MasonBooleanExpression1750 (run)
open MasonFullAtomUniverse (atoms pool projected)
open MasonCoefficientBooleanBridge (AtomModel Respects)
open MasonIncidenceModelCheck (prune)
open MasonSeparatorClassMinimum (project)
open MasonGlobalSeparator (differs)
open MasonClausePrune (mapped_mem)
open MasonExpressionNFFixture (dnfWidth dnf_width)
open MasonRecursiveAbsorption

structure Rewrite (A : Expr) where
  out : Expr
  width : dnfWidth out ≤ dnfWidth A
  truth : ∀ t,run t out=run t A
  support : ∀ {p},p∈atoms out → p∈atoms A

private def identity (A : Expr) : Rewrite A := ⟨A,Nat.le_refl _,fun _=>rfl,fun h=>h⟩

def absorbs : Expr → Expr → Prop
  | .meet X Y,B => X=B ∨ Y=B
  | _,_ => False

instance (A B : Expr) : Decidable (absorbs A B) := by
  cases A <;> unfold absorbs <;> infer_instance

theorem absorbsTruth (A B : Expr) (H : absorbs A B) (t : Row → Bool) :
    (run t A || run t B) = run t B := by
  have goal : (run t A || run t B) = run t B := by
    cases A <;> try exact False.elim H
    rename_i X Y
    rcases H with rfl|rfl
    · change ((run t X && run t Y) || run t X) = run t X
      cases run t X <;> cases run t Y <;> rfl
    · change ((run t X && run t Y) || run t Y) = run t Y
      cases run t X <;> cases run t Y <;> rfl
  exact goal

private def joinCore (A B : Expr) : Rewrite (.join A B) :=
  if H : absorbs A B then
    ⟨B,Nat.le_add_left _ _,fun t=>(absorbsTruth _ _ H t).symm,
     fun h=>List.mem_append.mpr (.inr h)⟩
  else if H : absorbs B A then
    ⟨A,Nat.le_add_right _ _,fun t=>by
      change run t A = (run t A || run t B)
      rw [Bool.or_comm, absorbsTruth _ _ H],
     fun h=>List.mem_append.mpr (.inl h)⟩
  else identity _
def compile : (A : Expr) → Rewrite A
  | .meet A B =>
    let a := compile A
    let b := compile B
    ⟨.meet a.out b.out,Nat.mul_le_mul a.width b.width,fun t=>by
      change (run t a.out && run t b.out)=(run t A && run t B)
      rw [a.truth,b.truth],
    fun h=>by
      rcases List.mem_append.mp h with h|h
      · exact List.mem_append.mpr (.inl (a.support h))
      · exact List.mem_append.mpr (.inr (b.support h))⟩
  | .join A B =>
    let a := compile A
    let b := compile B
    let r := joinCore a.out b.out
    ⟨r.out,Nat.le_trans r.width (Nat.add_le_add a.width b.width),fun t=>by
      rw [r.truth]
      change (run t a.out || run t b.out)=(run t A || run t B)
      rw [a.truth,b.truth],
    fun h=>by
      rcases List.mem_append.mp (r.support h) with h|h
      · exact List.mem_append.mpr (.inl (a.support h))
      · exact List.mem_append.mpr (.inr (b.support h))⟩
  | .atom p => identity (.atom p)
  | .top => identity .top
  | .bottom => identity .bottom

def rows (M : AtomModel) (A B : Expr) : List (List Row) :=
  (prune M (dnf (compile A).out) ++ prune M (dnf (compile B).out)).map
    (fun c=>project M c (pool M A B))

theorem predicate (M : AtomModel) (A B : Expr) (xs : List Row) :
    differs M (compile A).out (compile B).out xs = differs M A B xs := by
  unfold differs
  rw [(compile A).truth,(compile B).truth]

theorem completeness (M : AtomModel) (A B : Expr) (t : Row → Bool)
    (R : Respects M t) (H : run t A ≠ run t B) :
    ∃ xs,xs∈rows M A B ∧ differs M (compile A).out (compile B).out xs=true ∧
      xs.Sublist (projected M t A B) := by
  let a := compile A
  let b := compile B
  have pa {q : Row} (h : q∈atoms a.out) : q∈atoms A++atoms B :=
    List.mem_append.mpr (.inl (a.support h))
  have pb {q : Row} (h : q∈atoms b.out) : q∈atoms A++atoms B :=
    List.mem_append.mpr (.inr (b.support h))
  have N : run t a.out ≠ run t b.out := by rw [a.truth,b.truth]; exact H
  cases P : run t a.out <;> cases Q : run t b.out
  · exact False.elim (N (P.trans Q.symm))
  · obtain ⟨c,I,J,K,L⟩ := MasonReducedDnfMinimum.retained_uncovered M t R Q P
      (atoms A++atoms B) (fun _ h=>pb h)
    exact ⟨_,(mapped_mem _ _ _).mpr ⟨c,List.mem_append.mpr (.inr I),rfl⟩,
      (MasonGlobalSeparator.differs_exact _ _ _ _).mpr (fun E=>Bool.noConfusion (K.symm.trans (E.trans J))),L⟩
  · obtain ⟨c,I,J,K,L⟩ := MasonReducedDnfMinimum.retained_uncovered M t R P Q
      (atoms A++atoms B) (fun _ h=>pa h)
    exact ⟨_,(mapped_mem _ _ _).mpr ⟨c,List.mem_append.mpr (.inl I),rfl⟩,
      (MasonGlobalSeparator.differs_exact _ _ _ _).mpr (fun E=>Bool.noConfusion (J.symm.trans (E.trans K))),L⟩
  · exact False.elim (N (P.trans Q.symm))

private theorem mask (M : AtomModel) (c X : List Row) :
    MasonFullAtomUniverse.truthRows (MasonComputedSeparator.witness M c) X=project M c X := by
  induction X with
  | nil => rfl
  | cons p X ih => rw [MasonFullAtomUniverse.truthRows,project,ih]

theorem exactCost (M : AtomModel) (A B : Expr) (r : List Row) (I : r∈rows M A B) :
    projected M (MasonComputedSeparator.witness M r) A B=r := by
  obtain ⟨c,J,E⟩ := (mapped_mem _ _ _).mp I
  have h : MasonSeparatorClassMinimum.IncludedSupport M c (pool M A B) := by
    rcases List.mem_append.mp J with P|P
    · exact MasonDnfMinimumReduction.clause_in_pool M (compile A).out c _
        (MasonAntichain.subset _ _ c P)
        (fun _ H=>List.mem_append.mpr (.inl ((compile A).support H)))
    · exact MasonDnfMinimumReduction.clause_in_pool M (compile B).out c _
        (MasonAntichain.subset _ _ c P)
        (fun _ H=>List.mem_append.mpr (.inr ((compile B).support H)))
  rw [E]
  have v := MasonSeparatorClassMinimum.valuation_exact M c (pool M A B) h
  have u {s t : Row → Bool} (V : ∀ x,s x=t x) (X : List Row) :
      MasonFullAtomUniverse.truthRows s X=MasonFullAtomUniverse.truthRows t X := by
    induction X with
    | nil => rfl
    | cons x X ih => rw [MasonFullAtomUniverse.truthRows,MasonFullAtomUniverse.truthRows,V x,ih]
  exact (u v _).trans (mask M c _)

theorem certified (M : AtomModel) (A B : Expr) :
    match MasonFiniteSeparatorMinimum.search (differs M (compile A).out (compile B).out) (rows M A B) with
    | .none _ => MasonTreeModelCheck.SameTruth M A B
    | .best r _ _ _ =>
      differs M A B r=true ∧ projected M (MasonComputedSeparator.witness M r) A B=r ∧
      ∀ t,Respects M t → run t A≠run t B → r.length≤(projected M t A B).length := by
  split
  · rename_i N _
    intro t R
    by_cases H : run t A=run t B
    · exact H
    · obtain ⟨r,I,J,_⟩ := completeness M A B t R H
      cases (N r I).symm.trans J
  · rename_i r I H L _
    refine ⟨(predicate M A B r).symm.trans H, exactCost M A B r I,?_⟩
    intro t R E
    obtain ⟨s,P,Q,S⟩ := completeness M A B t R E
    exact Nat.le_trans (L s P Q) (List.Sublist.length_le S)

#print axioms compile
#print axioms predicate
#print axioms completeness
#print axioms exactCost
#print axioms certified

theorem clauses (A : Expr) : (dnf (compile A).out).length ≤ (dnf A).length := by
  rw [dnf_width,dnf_width]
  exact (compile A).width

private def x : Expr := .atom [1]
private def y : Expr := .atom [2]
private def z : Expr := .atom [3]
private def oldFixed : Expr := .join x (.meet y x)

theorem fourOrientations :
    (compile (.join (.meet x y) x)).out = x ∧
    (compile (.join (.meet y x) x)).out = x ∧
    (compile (.join x (.meet x y))).out = x ∧
    (compile oldFixed).out = x := ⟨rfl,rfl,rfl,rfl⟩

theorem oldGap :
    (MasonRecursiveAbsorption.compile oldFixed).out = oldFixed ∧
    (compile oldFixed).out = x ∧
    (dnf (MasonRecursiveAbsorption.compile oldFixed).out).length = 2 ∧
    (dnf (compile oldFixed).out).length = 1 := ⟨rfl,rfl,rfl,rfl⟩

theorem nested : (compile (.join (.meet z oldFixed) x)).out = x := rfl

#print axioms clauses
#print axioms oldGap
#print axioms nested
end CoefficientPole.MasonSymmetricAbsorption
