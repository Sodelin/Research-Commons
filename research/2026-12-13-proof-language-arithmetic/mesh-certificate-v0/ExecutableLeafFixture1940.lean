import ExecutableLeafScan1940
set_option autoImplicit false
namespace ExecutableLeafFixture
open ModulusZone (Value)
open RationalProgram (Form)
open ExecutableLeafScan (Hit find)
open MovingWindow (atom)
open SignedOrderCore (positive)

def a : Value := atom 1
def b : Value := ⟨3,2,positive 1⟩
def grid : StepMesh.Grid 1 a b := .leaf (by decide) (by unfold RelationalTail.Sep; decide)
def s : Form := .sum (.prod .input .input) (.const (atom (-2)))
def q : Form := .prod s s

/-- Same grid, three visibly different executable scan outcomes. -/
theorem crossed : find s grid = some (.cross a b) := rfl
theorem squared : find q grid = none := rfl
theorem endpoint : find (.sum .input (.const (atom (-1)))) grid = some (.zero a) := rfl

def kind : Option Hit → String
  | none => "no leaf event"
  | some (.zero _) => "exact endpoint zero"
  | some (.cross _ _) => "opposite-sign bracket"

#eval kind (find s grid)
#eval kind (find q grid)
#eval kind (find (.sum .input (.const (atom (-1)))) grid)

#print axioms crossed
#print axioms squared
#print axioms endpoint
end ExecutableLeafFixture
