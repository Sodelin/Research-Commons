import FixedReports
set_option autoImplicit false
namespace RationalProgram.Fixed.Example
open CutHost (rat)
open ModulusZone (Value)
open MovingWindow (atom)
open SignedOrderCore (positive weak)
open MixedMesh (stage)
open AdjacentSplice (Same)
def a := atom 0
def b := atom 1
def X := rat ⟨1,4,positive 3⟩
def Y := rat ⟨3,4,positive 3⟩
def l : Value := ⟨249,1000,positive 999⟩
def x : Value := ⟨251,1000,positive 999⟩
def y : Value := ⟨749000,1000000,positive 999999⟩
def r : Value := ⟨751,1000,positive 999⟩

theorem span : RealWindow.Span a b X Y :=
  ⟨fun _ p => CutAudit.down X.core (weak p) (show (0:Int)*4 < 1*1 by decide),
    CutHost.embed.mpr (show (1:Int)*4 < 3*4 by decide),
    fun _ q => CutAudit.up Y.core (weak q) (show (3:Int)*1 < 1*4 by decide)⟩

theorem snaps : Snap X (accuracy a b .input 10) l x ∧ Snap Y (accuracy a b .input 10) y r := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · change (249:Int)*4 < 1*1000; decide
  · change (1:Int)*1000 < 251*4; decide
  · unfold RelationalTail.Sep; decide
  · change (749000:Int)*4 < 3*1000000; decide
  · change (3:Int)*1000 < 751*4; decide
  · unfold RelationalTail.Sep; decide

def J := resolution a b .input (reserve 10)
theorem counts : J=322 ∧ RationalProgram.count x y J.toNat=160854000000 ∧
    cells a b .input 10=323 ∧ stage (index x y J)=161 := by decide

theorem fixed : Bracket 10 (positive 9) (approx a b .input 10 x y)
    (RealWindow.readings (graph .input) a b X Y) :=
  certified (a:=a) (b:=b) (f:=.input) (s:=.leaf) (show (0:Int)<1 from positive 0) rfl (positive 9) span snaps.1 snaps.2
theorem adaptive : Bracket 10 (positive 9) (localSum a b .input 10 x y)
    (RealWindow.readings (graph .input) a b X Y) :=
  represented (a:=a) (b:=b) (f:=.input) (show (0:Int)<1 from positive 0) True.intro (positive 9) (full _ _ .input)
    span snaps.1 snaps.2 (local_admits (a:=a) (b:=b) (f:=.input) (show (0:Int)<1 from positive 0) True.intro (positive 9) x y)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem coded : Same (approx a b .input 10 x y)
    (approx a b .input 10 x ⟨749,1000,positive 999⟩) := by
  unfold Same
  decide

theorem exact_values : Same (approx a b .input 10 x y)
      ⟨249*(323*500-249),323*500000,by decide⟩ ∧
    Same (localSum a b .input 10 x y) ⟨249*(161*500-249),161*500000,by decide⟩ := by
  unfold Same
  decide

#print axioms exact_values
#print axioms span
#print axioms snaps
#print axioms counts
#print axioms fixed
#print axioms adaptive
#print axioms coded
#eval (J,RationalProgram.count x y J.toNat,cells a b .input 10,stage (index x y J))
end RationalProgram.Fixed.Example
