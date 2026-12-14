import LiftedFTC
import NamedFTC
import PrimitiveIncrement
set_option autoImplicit false
namespace AccumulationFTC
open ModulusZone RelationalTail
open OrderedNames (Available)
open MovingWindow (Regular)
open SortedMovingCut (name)
open NamedSlope (Quotients)
open NamedGraph (Agree)

variable {D : Value → Prop} {G : Value → Value → Prop} {M L : Int}
variable {O X Y : Family} {P Q : Nat → Family}

theorem derivative (r : Regular D G M) (hm : 0<M)
    (lip : ArbitraryTag.Lip G L) (lift : NamedGraph.Lift G X Y)
    (so : Available D O) (co : Cauchy O)
    (ordered : ∀ n, Below O (P n))
    (positive : ∀ n, NamedFTC.Positive D (P n) (Q n))
    (a : NamedFTC.Tends P X) (b : NamedFTC.Tends Q X) :
    (∀ n, Agree (WidthCancel.scaled (P n) (Q n) (Quotients D G (P n) (Q n)))
      (PrimitiveIncrement.difference (name D G O (Q n)) (name D G O (P n)))) ∧
    (∀ n, CutShape.IsCut (Quotients D G (P n) (Q n))) ∧
    NamedFTC.Tends (fun n => Quotients D G (P n) (Q n)) Y := by
  obtain ⟨fixed,limit⟩ := NamedFTC.derivative r hm (LiftTrap.trap lip lift) lift.2.2.1
    (NamedGraph.lifted_cauchy lip lift) positive a b
  refine ⟨?_,fun n => (fixed n).1,limit⟩
  intro n
  obtain ⟨⟨sa,ca⟩,⟨sb,cb⟩,p,h,j⟩ := positive n
  have e := PrimitiveIncrement.increment r hm so sa sb co ca cb (ordered n) (NamedRate.below_sep h j)
  exact NamedGraph.trans (SortedMovingCut.supply r sa sb)
    (fixed n).2.2.2.1 ⟨e.2,e.1⟩

#print axioms derivative
end AccumulationFTC
