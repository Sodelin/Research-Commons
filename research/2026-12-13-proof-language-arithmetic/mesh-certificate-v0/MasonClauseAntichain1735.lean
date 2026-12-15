import MasonAntichain1735
set_option autoImplicit false
namespace CoefficientPole.MasonClauseAntichain
open MasonFiniteLattice (Row EqCoeff)
open MasonFiniteDistributivity (gcdf lcmf)
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (alias trans)
open MasonTotalLcmAlgebra (equivalent)
open MasonExpressionNF (Clauses Expr evalD evalC dnf cnf)
open MasonIntegralDecision (check check_exact)
open MasonAntichain (select Separated Transitive)

abbrev ddrop (a b : List Row) := check (gcdf a) (gcdf b)
abbrev cdrop (a b : List Row) := check (lcmf b) (lcmf a)

def pruneD (xs : Clauses) : Clauses := select ddrop xs
def pruneC (xs : Clauses) : Clauses := select cdrop xs

theorem check_trans {p q r : Row} (A : check p q=true) (B : check q r=true) : check p r=true := by
  obtain ⟨U⟩ := (check_exact _ _).mp A
  obtain ⟨V⟩ := (check_exact _ _).mp B
  exact (check_exact _ _).mpr ⟨trans U V⟩

theorem dAntichain (A : Clauses) : (pruneD A).Pairwise (Separated ddrop) := MasonAntichain.antichain _ _
theorem cAntichain (A : Clauses) : (pruneC A).Pairwise (Separated cdrop) := MasonAntichain.antichain _ _

theorem dPreserve (A : Clauses) : EqCoeff (evalD (pruneD A)) (evalD A) := by
  let xs := A.map gcdf
  let ys := (pruneD A).map gcdf
  have U : Nonempty (Integral (lcmf ys) (lcmf xs)) := by
    apply (MasonFiniteLattice.lcm_exact ys _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (MasonClausePrune.mapped_mem gcdf (pruneD A) p).mp M
    apply (MasonFiniteLattice.lcm_exact xs _).mp ⟨alias (fun _=>rfl)⟩
    exact (MasonClausePrune.mapped_mem gcdf A p).mpr ⟨a,MasonAntichain.subset _ A a H,E⟩
  have V : Nonempty (Integral (lcmf xs) (lcmf ys)) := by
    apply (MasonFiniteLattice.lcm_exact xs _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (MasonClausePrune.mapped_mem gcdf A p).mp M
    obtain ⟨b,J,F⟩ := MasonAntichain.cover ddrop (fun L R=>check_trans L R) A a H
    have j := (MasonClausePrune.mapped_mem gcdf (pruneD A) (gcdf b)).mpr ⟨b,J,rfl⟩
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
    obtain ⟨a,H,E⟩ := (MasonClausePrune.mapped_mem lcmf (pruneC A) p).mp M
    apply (MasonFiniteLattice.gcd_exact xs _).mp ⟨alias (fun _=>rfl)⟩
    exact (MasonClausePrune.mapped_mem lcmf A p).mpr ⟨a,MasonAntichain.subset _ A a H,E⟩
  have V : Nonempty (Integral (gcdf ys) (gcdf xs)) := by
    apply (MasonFiniteLattice.gcd_exact xs _).mpr
    intro p M
    obtain ⟨a,H,E⟩ := (MasonClausePrune.mapped_mem lcmf A p).mp M
    obtain ⟨b,J,F⟩ := MasonAntichain.cover cdrop (fun L R=>check_trans R L) A a H
    have j := (MasonClausePrune.mapped_mem lcmf (pruneC A) (lcmf b)).mpr ⟨b,J,rfl⟩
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

theorem fixtures :
    pruneD [[[4,4]],[[2,2]],[[-4,-4,0]]] = [[[-4,-4,0]]] ∧
    pruneC [[[2,2]],[[-4,-4,0]],[[4,4]]] = [[[2,2]]] ∧
    pruneD [[[4,4]],[[2,2]]] = [[[4,4]]] := ⟨rfl,rfl,rfl⟩

#print axioms check_trans
#print axioms dAntichain
#print axioms cAntichain
#print axioms dExact
#print axioms cExact
#print axioms fixtures
end CoefficientPole.MasonClauseAntichain
