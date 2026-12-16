import RealGrid
import DirectedWindowCalculus
set_option autoImplicit false

namespace RealTagTree0420
open CutHost (Point less)
open RelationalTail (Family)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open PrimitiveIncrement (difference)
open RateGate (Ready)
open RealGrid (Fine Tagged score)

abbrev Graph := Point → Point → Prop

/-- No rational ordinate, numerical grid coordinate, or sample selector is
    required of the graph. Leaves store the actual completed ordinate. -/
inductive Tree (G : Graph) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y T V} : less X Y → Fine k X Y → Tagged X T Y → G T V →
      Tree G k X Y (score X Y V)
  | join {X Y Z S U} : Tree G k X Y S → Tree G k Y Z U →
      Tree G k X Z (pair S U)

theorem complete {G : Graph} {k : Int} {X Y : Point} {S : Family}
    (h : Tree G k X Y S) : Ready S := by
  induction h with
  | leaf => exact RealGrid.weight _ _ _
  | join _ _ p q => exact ⟨PiecewiseMesh.supply.mpr ⟨p.1,q.1⟩,PiecewiseMesh.close p.2 q.2⟩

theorem ordered {G : Graph} {k : Int} {X Y : Point} {S : Family}
    (h : Tree G k X Y S) : less X Y := by
  induction h with
  | leaf p _ _ _ => exact p
  | join _ _ p q => exact CutHost.trans p q

/-- A local certificate that each cell is exactly an increment implies
    the whole tree is an increment. F supplies endpoint names, not values
    at selected tags. This is an exact lemma, not an integrability claim. -/
theorem exactTelescope {G : Graph} {k : Int} {X Y : Point} {S : Family}
    (F : Point → Family) (r : ∀ P, Ready (F P))
    (cell : ∀ A B T V, less A B → Fine k A B → Tagged A T B → G T V →
      Agree (score A B V) (difference (F B) (F A)))
    (h : Tree G k X Y S) : Agree S (difference (F Y) (F X)) := by
  induction h with
  | leaf a b c g => exact cell _ _ _ _ a b c g
  | @join A B C _ _ _ _ p q =>
    have l := PrimitiveIncrement.supply (r B).1 (r A).1
    have u := PrimitiveIncrement.supply (r C).1 (r B).1
    exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨l,u⟩)
      (DirectedWindowCalculus.pair_agree p q)
      (DirectedWindowCalculus.cocycle_names (r A) (r B) (r C))

/-- The older rational-rectangle closure embeds without changing any
    score family, endpoint or cutoff. -/
theorem fromRationalClosure {G : RationalDensity.Graph}
    {a c : ModulusZone.Value} {k : Int} {X Y : Point} {S : Family}
    (h : RealGrid.Partition G a c k X Y S) :
    Tree (ClosureTag.Adheres G a c) k X Y S := by
  induction h with
  | leaf p q r g => exact Tree.leaf p q r g
  | join _ _ p q => exact Tree.join p q

#print axioms fromRationalClosure
#print axioms complete
#print axioms ordered
#print axioms exactTelescope
end RealTagTree0420
