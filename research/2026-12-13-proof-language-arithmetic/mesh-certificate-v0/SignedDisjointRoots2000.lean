import SignedMidpointFixture2000
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace CoefficientPole.SignedDisjointRoots
open ModulusZone (Value)
open MovingWindow (atom)
open SignedMidpointFixture (q basis supportExpr)
open WindowSlope (le)
open RationalProgram (eval)
def west : Value := ⟨7,8,by decide⟩
def east : Value := ⟨9,8,by decide⟩
def lgrid : StepMesh.Grid 0 (atom 0) west :=
  .leaf (by decide) (by unfold RelationalTail.Sep; decide)
def rgrid : StepMesh.Grid 0 east (atom 2) :=
  .leaf (by decide) (by unfold RelationalTail.Sep; decide)

def RootIn (a b : Value) : Prop :=
  (∃ x, WindowOscillation.InWindow x a b ∧ (MasonGuardRational.read q x).v=0) ∨
  MasonGridRoot.BoundedRoot a b (MasonGuardRational.read q)

theorem disjoint : ¬le east west := by decide

theorem two_cuts : RootIn (atom 0) west ∧ RootIn east (atom 2) := by
  constructor
  · exact MasonGridRoot.actual basis lgrid (.inr (.inr (.inr ⟨by decide,by decide⟩)))
  · exact MasonGridRoot.actual basis rgrid (.inr (.inr (.inl ⟨by decide,by decide⟩)))

#print axioms disjoint
#print axioms two_cuts
end CoefficientPole.SignedDisjointRoots
