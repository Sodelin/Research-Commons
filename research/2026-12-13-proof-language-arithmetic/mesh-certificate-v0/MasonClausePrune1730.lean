import MasonIntegralDecision1730
set_option autoImplicit false
namespace CoefficientPole.MasonClausePrune
open MasonFiniteLattice (Row EqCoeff)
open MasonFiniteDistributivity (gcdf lcmf)
open MasonExpressionNF (Clauses Expr evalD evalC dnf cnf)
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (alias trans)
open MasonTotalLcmAlgebra (equivalent)
open MasonIntegralDecision (check check_exact)

/-- Query only clauses that survive suffix pruning. A discarded clause
    therefore has a directly retained witness, not another discarded clause. -/
def hit {a : Type} (drop : a→a→Bool) (p : a) : List a→Bool
  | [] => false
  | q::qs => if drop p q then true else hit drop p qs

def prune {a : Type} (drop : a→a→Bool) : List a→List a
  | [] => []
  | p::ps => let ys := prune drop ps
             if hit drop p ys then ys else p::ys

theorem hit_witness {a : Type} (drop : a→a→Bool) (p : a) (xs : List a)
    (H : hit drop p xs=true) : ∃ q,q∈xs ∧ drop p q=true := by
  induction xs with
  | nil => cases H
  | cons q qs ih =>
    cases E : drop p q with
    | true => exact ⟨q,.head _,E⟩
    | false =>
      change (if drop p q then true else hit drop p qs)=true at H
      rw [E] at H
      obtain ⟨r,M,F⟩ := ih H
      exact ⟨r,.tail _ M,F⟩

theorem retained {a : Type} (drop : a→a→Bool) (xs : List a) :
    ∀ p,p∈prune drop xs → p∈xs := by
  induction xs with
  | nil => exact fun _ H=>H
  | cons p ps ih =>
    intro q H
    change q∈(if hit drop p (prune drop ps) then prune drop ps else p::prune drop ps) at H
    cases E : hit drop p (prune drop ps) with
    | true =>
      rw [E] at H
      exact .tail _ (ih q H)
    | false =>
      rw [E] at H
      cases H with
      | head => exact .head _
      | tail _ H => exact .tail _ (ih q H)

theorem covered {a : Type} (drop : a→a→Bool) (xs : List a) :
    ∀ p,p∈xs → ∃ q,q∈prune drop xs ∧ (p=q ∨ drop p q=true) := by
  induction xs with
  | nil =>
    intro _ H
    cases H
  | cons p ps ih =>
    intro q H
    change ∃ w,w∈(if hit drop p (prune drop ps) then prune drop ps else p::prune drop ps) ∧
      (q=w ∨ drop q w=true)
    cases E : hit drop p (prune drop ps) with
    | true =>
      cases H with
      | head =>
        obtain ⟨w,M,D⟩ := hit_witness drop p (prune drop ps) E
        exact ⟨w,M,.inr D⟩
      | tail _ H => exact ih q H
    | false =>
      cases H with
      | head => exact ⟨p,.head _,.inl rfl⟩
      | tail _ H =>
        obtain ⟨w,M,D⟩ := ih q H
        exact ⟨w,.tail _ M,D⟩

theorem mapped_mem {a b : Type} (f : a→b) (xs : List a) (y : b) :
    y∈xs.map f ↔ ∃ x,x∈xs ∧ y=f x := by
  induction xs with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨_,H,_⟩; cases H
  | cons a xs ih =>
    constructor
    · intro H
      cases H with
      | head => exact ⟨a,.head _,rfl⟩
      | tail _ H =>
        obtain ⟨b,M,E⟩ := ih.mp H
        exact ⟨b,.tail _ M,E⟩
    · intro ⟨b,M,E⟩
      cases M with
      | head => rw [E]; exact .head _
      | tail _ M => exact .tail _ (ih.mpr ⟨b,M,E⟩)

def pruneD (A : Clauses) : Clauses := prune (fun a b=>check (gcdf a) (gcdf b)) A
def pruneC (A : Clauses) : Clauses := prune (fun a b=>check (lcmf b) (lcmf a)) A

theorem dPreserve (A : Clauses) : EqCoeff (evalD (pruneD A)) (evalD A) := by
  let xs := A.map gcdf
  let ys := (pruneD A).map gcdf
  have U : Nonempty (Integral (lcmf ys) (lcmf xs)) := by
    apply (MasonFiniteLattice.lcm_exact ys _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (mapped_mem gcdf (pruneD A) p).mp M
    apply (MasonFiniteLattice.lcm_exact xs _).mp ⟨alias (fun _=>rfl)⟩
    exact (mapped_mem gcdf A p).mpr ⟨a,retained _ A a H,E⟩
  have V : Nonempty (Integral (lcmf xs) (lcmf ys)) := by
    apply (MasonFiniteLattice.lcm_exact xs _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (mapped_mem gcdf A p).mp M
    obtain ⟨b,J,F⟩ := covered (fun a b=>check (gcdf a) (gcdf b)) A a H
    have j := (mapped_mem gcdf (pruneD A) (gcdf b)).mpr ⟨b,J,rfl⟩
    obtain ⟨D⟩ := (MasonFiniteLattice.lcm_exact ys _).mp ⟨alias (fun _=>rfl)⟩ _ j
    cases F with
    | inl e => exact ⟨(E.trans (congrArg gcdf e)).symm ▸ D⟩
    | inr e =>
      obtain ⟨B⟩ := (check_exact _ _).mp e
      exact ⟨E.symm ▸ trans B D⟩
  obtain ⟨P⟩ := U
  obtain ⟨Q⟩ := V
  exact equivalent (MasonFiniteLattice.lcm_normalized ys) (MasonFiniteLattice.lcm_normalized xs) P Q

theorem cPreserve (A : Clauses) : EqCoeff (evalC (pruneC A)) (evalC A) := by
  let xs := A.map lcmf
  let ys := (pruneC A).map lcmf
  have U : Nonempty (Integral (gcdf xs) (gcdf ys)) := by
    apply (MasonFiniteLattice.gcd_exact ys _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (mapped_mem lcmf (pruneC A) p).mp M
    apply (MasonFiniteLattice.gcd_exact xs _).mp ⟨alias (fun _=>rfl)⟩
    exact (mapped_mem lcmf A p).mpr ⟨a,retained _ A a H,E⟩
  have V : Nonempty (Integral (gcdf ys) (gcdf xs)) := by
    apply (MasonFiniteLattice.gcd_exact xs _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (mapped_mem lcmf A p).mp M
    obtain ⟨b,J,F⟩ := covered (fun a b=>check (lcmf b) (lcmf a)) A a H
    have j := (mapped_mem lcmf (pruneC A) (lcmf b)).mpr ⟨b,J,rfl⟩
    obtain ⟨D⟩ := (MasonFiniteLattice.gcd_exact ys _).mp ⟨alias (fun _=>rfl)⟩ _ j
    cases F with
    | inl e => exact ⟨(E.trans (congrArg lcmf e)).symm ▸ D⟩
    | inr e =>
      obtain ⟨B⟩ := (check_exact _ _).mp e
      exact ⟨E.symm ▸ trans D B⟩
  obtain ⟨P⟩ := V
  obtain ⟨Q⟩ := U
  exact equivalent (MasonFiniteLattice.gcd_normalized ys) (MasonFiniteLattice.gcd_normalized xs) P Q

theorem dExact (E : Expr) : EqCoeff (evalD (pruneD (dnf E))) (MasonExpressionNF.eval E) :=
  fun k=>(dPreserve (dnf E) k).trans (MasonExpressionNF.exact_dnf E k)

theorem cExact (E : Expr) : EqCoeff (evalC (pruneC (cnf E))) (MasonExpressionNF.eval E) :=
  fun k=>(cPreserve (cnf E) k).trans (MasonExpressionNF.exact_cnf E k)

#print axioms retained
#print axioms covered
#print axioms dPreserve
#print axioms cPreserve
#print axioms dExact
#print axioms cExact
end CoefficientPole.MasonClausePrune
