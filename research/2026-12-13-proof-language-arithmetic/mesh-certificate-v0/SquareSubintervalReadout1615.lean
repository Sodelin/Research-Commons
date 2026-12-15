import SquareSubstitutionIff1610
import SquareLocalSubstitution
set_option autoImplicit false
namespace SquareSubintervalReadout
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open MovingWindow (atom)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)
open RationalSquareObstruction (squarePulled)
open SquareTaggedTransport (sq square_le)
open CutHost (rat)
open RealWindow (readings)
open SignedOrderCore PairArithmetic
variable {G : Graph} {a b : Value}

private theorem positive_num (a : Value) (h : le (atom 1) a) : 0<a.v := by
  change (1:Int)*a.d≤a.v*1 at h
  rw [Int.one_mul,timesComm a.v 1,Int.one_mul] at h
  exact tri a.pos h

theorem exact_ordinary (g : Integrates G (atom 1) (atom 4)) (ax : le (atom 1) a)
    (ab : lt a b) (yb : le b (atom 2)) :
    Agree (ordinary (squarePulled G) a b) (ordinary G (sq a) (sq b)) := by
  obtain ⟨B,hB,h⟩ := IntegralOrdinateBound.bounded g
  exact SquareLocalSubstitution.rational_subinterval hB (fun _ _ p q e=>h _ _ p q e) g ax ab yb

theorem source_restriction (g : Integrates G (atom 1) (atom 4))
    (d : SquarePreimageAdmission.PreimageDense G (atom 1) (atom 2))
    (ax : le (atom 1) a) (ab : lt a b) (yb : le b (atom 2)) :
    Integrates (squarePulled G) a b :=
  (IntrinsicNamedAddition.restrict (((SquareSubstitutionIff.exact g).mp d).1) ax ab yb).1

/-- Exact equality of the independently named, rational-anchored
    subinterval readings. Target integrability supplies the amplitude;
    source support supplies non-vacuous local observations. -/
theorem anchors (g : Integrates G (atom 1) (atom 4))
    (d : SquarePreimageAdmission.PreimageDense G (atom 1) (atom 2))
    (ax : le (atom 1) a) (ab : lt a b) (yb : le b (atom 2)) :
    Agree (readings (squarePulled G) (atom 1) (atom 2) (rat a) (rat b))
      (readings G (atom 1) (atom 4) (rat (sq a)) (rat (sq b))) := by
  have s := ((SquareSubstitutionIff.exact g).mp d).1
  have l := IntrinsicNamedAddition.restrict s ax ab yb
  have u := IntrinsicNamedAddition.restrict g (square_le (refl _) ax)
    (StrictSquareWindow.strictly_increasing (positive_num a ax) ab)
    (square_le (Spike.Stack.transV ax (weak ab)) yb)
  exact NamedGraph.trans u.1.1
    (NamedGraph.trans l.1.1 ⟨l.2.2,l.2.1⟩ (exact_ordinary g ax ab yb)) u.2

theorem local_iff (g : Integrates G (atom 1) (atom 4))
    (ax : le (atom 1) a) (ab : lt a b) (yb : le b (atom 2)) :
    SquarePreimageAdmission.PreimageDense G a b ↔
      Integrates (squarePulled G) a b ∧ Agree (ordinary (squarePulled G) a b) (ordinary G (sq a) (sq b)) := by
  constructor
  · intro h
    have s := OrdinaryTag.supply.mpr ⟨ab,SquarePreimageAdmission.density_iff.mpr h⟩
    have u := IntrinsicNamedAddition.restrict g (square_le (refl _) ax)
      (StrictSquareWindow.strictly_increasing (positive_num a ax) ab)
      (square_le (Spike.Stack.transV ax (weak ab)) yb)
    have e := exact_ordinary g ax ab yb
    exact ⟨⟨s,CleanCut.cut s (NamedGraph.trans u.1.1 e ⟨e.2,e.1⟩).1⟩,e⟩
  · intro h
    exact SquarePreimageAdmission.density_iff.mp (OrdinaryTag.supply.mp h.1.1).2

#print axioms local_iff
#print axioms exact_ordinary
#print axioms source_restriction
#print axioms anchors
end SquareSubintervalReadout
