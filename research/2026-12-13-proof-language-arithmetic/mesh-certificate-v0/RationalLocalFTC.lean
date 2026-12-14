import SlopeConverse
import WindowComplete
set_option autoImplicit false
namespace RationalLocalFTC
open ModulusZone RelationalTail WindowAddition WindowSlope

variable {G : Value → Value → Prop} {x y l u : Value}

-- Local band control entails strict integral cut inequalities.
-- Supply/Cauchy are only needed to ensure the resulting cut represents a value.
theorem completed {L : Int} (lip : ArbitraryTag.Lip G L)
    (total : ∀ p : Value, ∃ z, AdjacentSplice.Sat G p z)
    (loc : Local G x y) (lo : lt l y) (hi : lt y u) :
    ∃ r s, lt r x ∧ lt x s ∧
      ∀ a b, le r a → lt a b → le b s →
        CutShape.IsCut (window G a b) ∧
        Lower (window G a b) (area a b l) ∧ Upper (window G a b) (area a b u) := by
  obtain ⟨r,s,rx,xs,h⟩ := all_secants loc lo hi
  refine ⟨r,s,rx,xs,?_⟩
  intro a b ra ab bs
  refine ⟨WindowComplete.window_cut lip (SignedOrderCore.weak ab) (fun p _ _ => total p),?_⟩
  exact (h a b ra ab bs).2

-- No global Lipschitz bound: a given nearby interval needs only its own
-- supplied convergence, independent of how it was obtained.
theorem completed_local (loc : Local G x y) (lo : lt l y) (hi : lt y u) :
    ∃ r s, lt r x ∧ lt x s ∧
      ∀ a b, le r a → lt a b → le b s →
        Supply (window G a b) → Cauchy (window G a b) →
        CutShape.IsCut (window G a b) ∧
        Lower (window G a b) (area a b l) ∧ Upper (window G a b) (area a b u) := by
  obtain ⟨r,s,rx,xs,h⟩ := all_secants loc lo hi
  exact ⟨r,s,rx,xs,fun a b ra ab bs q c => ⟨CutShape.cut q c,(h a b ra ab bs).2⟩⟩

#print axioms completed
#print axioms completed_local
end RationalLocalFTC
