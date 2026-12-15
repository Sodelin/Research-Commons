import LedgerCheckerExtensional
import LedgerGaugeRigidity
set_option autoImplicit false
namespace LedgerCheckerTagGap
open ModulusZone (Value)
open AdjacentSplice (Same Sat read same_trans)
open ArbitraryTag (Table)
open LedgerGaugeRigidity.Fixture (grid)
open LedgerNormalizedTree (Tree realized)
open LedgerTreeChecker (Claim check)
open LedgerCheckerExtensional (checker_ext)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic

def pulse (n d : Int) : Int := if n=d then 2 else 0

/-- One rationally unambiguous graph: 2 at 1, zero elsewhere. -/
def graph (x y : Value) : Prop := Same y (atom (pulse x.v x.d))

theorem single_valued {x y z : Value} (a : graph x y) (b : graph x z) : Same y z :=
  same_trans a b.symm

def L : Table graph grid where
  S := 1
  pos := positive 0
  h := 1
  tag := fun i=>grid.node i
  val := fun i=>pulse (grid.node i) 1
  inside := fun i h=>⟨refl _,grid.ordered i h⟩
  mesh := LedgerGaugeRigidity.Fixture.tags.mesh
  valid := fun _ _=>rfl

def R : Table graph grid where
  S := 1
  pos := positive 0
  h := 1
  tag := fun i=>grid.node (i+1)
  val := fun i=>pulse (grid.node (i+1)) 1
  inside := fun i h=>⟨grid.ordered i h,refl _⟩
  mesh := LedgerGaugeRigidity.Fixture.tags.mesh
  valid := fun _ _=>rfl

def sat (A : Table graph grid) : Table (Sat graph) grid :=
  { A with valid := fun i h => ⟨_,_,A.valid i h,rfl,rfl⟩ }

def leftTree : Tree graph grid := .leaf (sat L)
def rightTree : Tree graph grid := .leaf (sat R)

/-- An exact endpoint/total checker cannot recover even the tag and
    ordinate on the first positive cell. Both outputs are legal tables of
    the SAME single-valued graph, not different hidden graph models. -/
theorem nonidentification :
    (∀ c : Claim, check leftTree c=check rightTree c) ∧
      L.tag 0≠R.tag 0 ∧ L.val 0≠R.val 0 ∧
      (read L).v=2 ∧ (read R).v=2 := by
  refine ⟨(checker_ext leftTree rightTree).mpr ⟨⟨rfl,rfl⟩,rfl⟩,?_,?_,rfl,rfl⟩
  · change (0:Int)≠1
    decide
  change (0:Int)≠2
  decide

theorem overlap_rejects :
    ¬LedgerOverlayBridge.Compatible (p:=grid) (q:=grid) ⟨rfl,rfl⟩ (sat L) (sat R) := by
  intro h
  have m := h 0 (by decide) 0 (by decide) (by decide)
  exact (show (0:Int)≠2 by decide) m

#print axioms single_valued
#print axioms nonidentification
#print axioms overlap_rejects
end LedgerCheckerTagGap
