import CircleAtlas
import HemisphereDecode
set_option autoImplicit false
namespace CircleCover
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open CircleCompletion (Weak Up Down)
open MovingWindow (atom)
open OrientedCut (neg involution)
open CutAudit (lt)
open WindowSlope (le)
open CircleSigned (Snap Domain Norm)
open CircleChart (sq)
open CircleCartesian (norm times)
variable {A B : Point} {x y z : Value} {k n a b d : Int}

open CircleSigned (Readout inverseScale decode recover_signed)
open AdjacentSplice (Same)

def forward (x y : Value) : Axis → Value
  | .east => x
  | .north => y
  | .west => neg x
  | .south => neg y

def cross (x y : Value) : Axis → Value
  | .east => y
  | .north => neg x
  | .west => neg y
  | .south => x

def lookup (x y : Value) (i : Axis) := decode (forward x y i) (cross x y i)

theorem push (e : Snap k A x) : Snap k (reflect A) (neg x) := by
  have t := CircleSigned.valid_iff.mp (show CircleSigned.Valid x from ⟨e.1,e.2.1⟩)
  have a := negOrder t.1
  rw [Int.neg_neg] at a
  have b := (CircleSigned.valid_iff (t:=neg x)).mpr ⟨negOrder t.2,a⟩
  exact ⟨b.1,b.2,reverse_observation e.2.2⟩

theorem spin (i : Axis) (e : Snap k A x) (f : Snap k B y) :
    Snap k (front A B i) (forward x y i) ∧ Snap k (lateral A B i) (cross x y i) := by
  cases i
  · exact ⟨e,f⟩
  · exact ⟨f,push e⟩
  · exact ⟨push e,push f⟩
  · exact ⟨push f,e⟩

theorem from_chart {i : Axis} (c : Chart A B i) :
    ∃ T, Readout (front A B i) (lateral A B i) T ∧
      (∀ k : Int, 0<k → ∀ u v, Snap (inverseScale k) A u → Snap (inverseScale k) B v →
        10*(forward u v i).d < 8*((forward u v i).d+(forward u v i).v) ∧
        CircleSigned.front (forward u v i) = forward u v i ∧ Snap k T (lookup u v i)) ∧
      ∀ U, Readout (front A B i) (lateral A B i) U → CutHost.Same T U := by
  obtain ⟨T,w,t⟩ := c.2.2
  refine ⟨T,w,?_,t⟩
  intro k hk u v l r
  obtain ⟨p,q⟩ := spin i l r
  have b : 8≤inverseScale k := scale (positive 1) (scale (positive 1) (scale (positive 1)
    (show 1≤k from hk)))
  obtain ⟨f,g⟩ := margin c.1.1 b p.2.2
  refine ⟨g,?_,recover_signed hk w p q⟩
  have a : 0<(forward u v i).v := by
    apply reflectPos (show (0:Int)<8 from positive 7)
    rw [timesComm]
    exact tri (mulPos (positive 1) (forward u v i).pos) (weak f)
  unfold CircleSigned.front
  rw [if_neg (noLt (weak a))]

theorem direct (a : Domain A) (b : Domain B) (h : Norm A B)
    (r : Snap 32 A x) (s : Snap 32 B y) :
    ∃ T, Readout (front A B (axis x y)) (lateral A B (axis x y)) T ∧
      Snap 4 T (lookup x y (axis x y)) := by
  obtain ⟨T,e,g,_⟩ := from_chart (chosen a b h r s)
  exact ⟨T,e,(g 4 (positive 3) x y r s).2.2⟩

theorem test : Same (lookup P Q (axis P Q)) ⟨4,7,positive 6⟩ ∧
    Same (lookup P Q (axis half Q)) ⟨-3,11,positive 10⟩ := by
  unfold Same
  decide

#print axioms push
#print axioms spin
#print axioms from_chart
#print axioms direct
#print axioms test
#eval ((lookup P Q .east).v,(lookup P Q .east).d)
#eval ((lookup P Q .north).v,(lookup P Q .north).d)
end CircleCover
