import OrdinaryDenseEdits
import ClosedPointEdit
import CanonicalSecant
import WindowFTC
set_option autoImplicit false
namespace OrdinaryThinGap
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open RelationalTail (Sep)
open MovingWindow (atom Near)
open CutHost (rat)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open OrdinaryPointEdit (edit)
open SignedOrderCore PairArithmetic
variable {G : Graph} {a b t v w : Value}

/-- Shrinking brackets constrain all ordinate choices at the center,
    unlike ordinary integration, which ignores bounded singleton changes. -/
theorem fiber_unique (at' : le a t) (tb : le t b)
    (thin : WindowFTC.ThinAt G a b (rat t)) (gv : G t v) (gw : G t w) : Same v w := by
  apply CanonicalSecant.near_same
  intro k hk
  obtain ⟨l,u,⟨p,q,lp,uq,fit⟩,close⟩ := thin k hk
  have hv := fit t v at' tb lp uq gv
  have hw := fit t w at' tb lp uq gw
  exact ⟨fun e=>close (CutMesh.left hk hv.1 (CutMesh.right hk hw.2 e)),
    fun e=>close (CutMesh.left hk hw.1 (CutMesh.right hk hv.2 e))⟩

def half : Value := ⟨1,2,positive 1⟩
def choices (v : Value) := v=atom 0 ∨ v=atom 1
def baseline := OrdinaryDenseEdits.flat (atom 0)
def changed := edit half baseline choices

theorem same_integral :
    Integrates baseline (atom 0) (atom 1) ∧ Integrates changed (atom 0) (atom 1) ∧
    SameTests baseline changed (atom 0) (atom 1) := by
  have g : Integrates baseline (atom 0) (atom 1) :=
    ⟨OrdinaryTag.supply.mpr ⟨positive 0,fun t _ _ l r p q=>⟨t,atom 0,l,r,p,q,rfl⟩⟩,
      OrdinaryDenseEdits.flat_cut⟩
  refine ⟨g,ClosedPointEdit.preserved (m:=half) (positive 0) ?_ ?_ g ?_⟩
  · change (0:Int)≤1
    exact weak (positive 0)
  · change (1:Int)≤2
    exact (by decide : (1:Int)≤2)
  refine ⟨atom 0,atom 1,?_⟩
  rintro w (rfl|rfl)
  · exact ⟨refl _,weak (positive 0)⟩
  exact ⟨weak (positive 0),refl _⟩

theorem no_bracket : ¬WindowFTC.ThinAt changed (atom 0) (atom 1) (rat half) := by
  intro h
  have p : changed half (atom 0) := .inr ⟨rfl,.inl rfl⟩
  have q : changed half (atom 1) := .inr ⟨rfl,.inr rfl⟩
  have v := fiber_unique (show le (atom 0) half from weak (positive 0))
    (show le half (atom 1) from (by change (1:Int)≤2; decide)) h p q
  exact (show (0:Int)≠1 by decide) v

theorem baseline_thin : WindowFTC.ThinAt baseline (atom 0) (atom 1) (rat half) := by
  intro k hk
  have p : (rat half).L (atom 0) := positive 0
  have q : (rat half).U (atom 1) := by change (1:Int)<2; decide
  refine ⟨atom 0,atom 0,⟨atom 0,atom 1,p,q,?_⟩,?_⟩
  · intro t v _ _ _ _ h
    exact ⟨GaugeReplay.carryLe rfl h.symm (refl _),GaugeReplay.carryLe h.symm rfl (refl _)⟩
  exact fun e=>noLt (refl _) (RelationalTail.pos hk e)

theorem no_readout (V : CutHost.Point) :
    ¬WindowFTC.Law changed (atom 0) (atom 1) (rat half) V := by
  intro h
  apply no_bracket
  intro j hj
  obtain ⟨_,l,u,hl,hu,e,_⟩ := ClosureTag.exists_estimate V hj
  exact ⟨l,u,h l u hl hu,e⟩

#print axioms baseline_thin
#print axioms no_readout
#print axioms fiber_unique
#print axioms same_integral
#print axioms no_bracket
end OrdinaryThinGap

