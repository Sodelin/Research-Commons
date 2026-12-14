import TubeField
import GaugeFiniteAtlas
import LebesgueMargin
set_option autoImplicit false
namespace TubePatch
open ModulusZone (Value)
open AdjacentSplice (Same delta)
open WindowSlope (le area)
open CutAudit (lt)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveChord (Error merge)
open GaugeLedger (unit)
open RelationalTail (Late Sep Supply Cauchy)
open OrdinaryTag (Sum)
open MovingWindow (Near)
open RationalAnchor (At)
open RationalDensity (Dense Graph)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open CutShape (IsCut)
open GaugeReplay (carryLe carryAdd)
open RelationalTail (Family lower_cutoff Lower Upper)
open NamedGraph (Agree)
open GaugeReplay (carrySep carryArea carryLt)
open GaugeBalls (low high interval)
open IncrementFTC (weight)
open PrimitiveIncrement (difference)
variable {a b x y z u v t w : Value} {k j m : Int} {G : Graph} {P : Value → Family} {n : Nat}

open FamilyFTC (Total trans)
open TubeFTC (solid Solid center graph NameGraph stageLe)
open RateGate (Ready)
open PiecewiseMesh (pair assemble)
open RationalDensity (Band)
open PrimitiveRate (formed)
open MetricChart (Close)
open GridReadout (Tube)
variable {H : NameGraph} {U V : Family}

open FamilyFTC (sym shiftSep extension)
open CutHost (Point)
open RealGrid (guess)
open RealWindow (Span)
open MovingWindow (atom)
open FreeSeam (Block Box)
variable {X Y Z T : Point} {l r p q : Value}

variable {S : Family}

open CutHost (rat less)
open ClosureTag (Inside)
variable {A B : Point}

open MovingSeam (PlusCuts)
variable {C : Point} {W L R : Family}

open TubeSlope (Shadows)
open TubeFTC (Accept Exact Domain clip)
variable {K : NameGraph}

open TubeFTC (Secants)
open RelationalTail (mid)
variable {E : Value → Value → Prop}

-- The only finite data are candidate boundary pairs. A patch can be
-- certified on demand without a finite list of functions or evaluators.
def Atlas (a b : Value) (E : Value → Value → Prop) :=
  ∃ N : Nat, ∃ L R : Nat → Value, ∀ x, le a x → le x b →
    ∃ i, i<N ∧ lt (L i) x ∧ lt x (R i) ∧ E (L i) (R i)

def Hits (E : Value → Value → Prop) (x y : Value) :=
  ∃ l r, lt l x ∧ lt y r ∧ E l r

theorem smaller (p : lt x y) (q : le y z) : lt x z :=
  (show (rat x).U z from CutAudit.up (rat x).core q p)

theorem larger (p : le x y) (q : lt y z) : lt x z :=
  (show (rat z).L x from CutAudit.down (rat z).core p q)

private theorem slot {d : 0<m} {i j : Int}
    (u : Same ⟨i,m,d⟩ x) (v : Same ⟨j,m,d⟩ y) (p : lt x y) : Sep m x y := by
  have g := carryLt u.symm v.symm p
  change i*m<j*m at g
  rw [timesComm i,timesComm j] at g
  have h : m*1≤m*(j-i) := scale d ((gap _ _).mp (ltUnscale d g))
  rw [timesComm _ 1,Int.one_mul] at h
  apply carrySep u v
  change m*m ≤ m*(j*m-i*m)
  rw [timesComm j,timesComm i,←timesSub]
  exact scale d h

-- If the patch of x does not reach y, its right boundary is in [x,y].
-- A patch at that one boundary contains BOTH points by stock spacing.
theorem cover (h : Atlas a b E) :
    ∃ m : Int, 0<m ∧ ∀ x y, le a x → lt x y → le y b → ¬Sep m x y → Hits E x y := by
  obtain ⟨N,L,R,f⟩ := h
  obtain ⟨D,d,g⟩ := GaugeFiniteAtlas.align N L R
  refine ⟨D,d,?_⟩
  intro x y ax xy yb sm
  obtain ⟨i,hi,l,r,e⟩ := f x ax (trans (weak xy) yb)
  by_cases z : y.v*(R i).d < (R i).v*y.d
  · exact ⟨_,_,l,z,e⟩
  have ry : le (R i) y := order z
  obtain ⟨j,hj,l',r',e'⟩ := f (R i) (trans ax (weak r)) (trans ry yb)
  obtain ⟨_,_,_,p⟩ := g i hi
  obtain ⟨_,_,u,v⟩ := g j hj
  refine ⟨_,_,?_,?_,e'⟩
  · by_cases i' : (L j).v*x.d < x.v*(L j).d
    · exact i'
    exact False.elim (sm (CutMesh.left d (order i') (CutMesh.right d ry (slot u p l'))))
  by_cases j' : y.v*(R j).d < (R j).v*y.d
  · exact j'
  exact False.elim (sm (CutMesh.left d (weak r) (CutMesh.right d (order j') (slot p v r'))))

#print axioms cover
end TubePatch
