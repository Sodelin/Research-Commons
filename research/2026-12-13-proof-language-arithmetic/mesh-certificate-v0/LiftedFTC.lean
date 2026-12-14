import LiftTrap
import SecantPaths
import CleanCut
set_option autoImplicit false
namespace LiftedFTC
open ModulusZone RelationalTail

variable {G : Value → Value → Prop} {X Y F : Family} {L : Int}

theorem path (lip : ArbitraryTag.Lip G L) (lift : NamedGraph.Lift G X Y)
    (s : Supply F) (f : SecantPaths.Follows G X F) :
    CutShape.IsCut F ∧ ∀ p, (Lower F p ↔ Lower Y p) ∧ (Upper F p ↔ Upper Y p) := by
  have e := SecantPaths.shrinking lift.2.2.1 (NamedGraph.lifted_cauchy lip lift)
    (LiftTrap.trap lip lift) s f
  exact ⟨CleanCut.cut s e.1,e.2⟩

theorem total_path (lip : ArbitraryTag.Lip G L) (total : ∀ x, ∃ y, G x y)
    (sx : Supply X) (cx : Cauchy X) (s : Supply F) (f : SecantPaths.Follows G X F) :
    CutShape.IsCut F ∧ ∀ p, (Lower F p ↔ Lower (NamedGraph.image G X) p) ∧
      (Upper F p ↔ Upper (NamedGraph.image G X) p) :=
  path lip (NamedGraph.exists_of_total lip total cx sx) s f

#print axioms path
#print axioms total_path
end LiftedFTC
