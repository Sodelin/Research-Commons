import EulerFactorialAgreement0410
import FactorialIrrational0410
set_option autoImplicit false
namespace CoefficientPole.EulerIrrational0410
open ModulusZone (Value)
open CutHost (rat)
open DeductiveEuler0340 (e)
open NamedGraph (Agree constant)
open RelationalTail (Supply Cauchy)

/-- The area-defined point cannot be any rational cut. This transfers
    the factorial integrality obstruction to the independently built e. -/
theorem irrational (q : Value) : ¬ CutHost.Same e (rat q) := by
  intro H
  have S : Supply (constant q) := fun n => ⟨q,n,Nat.le_refl _,rfl⟩
  have C : Cauchy (constant q) := by
    intro j J
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ P
    exact Int.lt_irrefl _ (RelationalTail.pos J P)
  have R := RealGrid.ready (rat q)
  have U : Agree (RealGrid.guess (rat q)) (constant q) :=
    CofinalSameAgreement0215.agree R.2 C
      (fun n => ⟨q,q,RealGrid.fixed q n,⟨n,Nat.le_refl _,rfl⟩,rfl⟩)
  have E := RealGrid.ready e
  have G : Agree (RealGrid.guess e) (RealGrid.guess (rat q)) :=
    (RelationalTail.same_iff E.1 R.1 E.2 R.2).mpr (fun p =>
      ((RealGrid.tests e p).1.trans ((H p).1.trans (RealGrid.tests (rat q) p).1.symm)))
  exact FactorialIrrational0410.noRational q
    (NamedGraph.trans E.1 EulerFactorialAgreement0410.agrees (NamedGraph.trans R.1 G U))

#print axioms irrational
end CoefficientPole.EulerIrrational0410
