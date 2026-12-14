import CircleLookup
set_option autoImplicit false
namespace CircleTransition
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open CircleCover (Axis front lateral forward cross reflect lookup)
open CircleSigned (Snap Readout inverseScale)
open OrientedCut (neg involution)
open CircleChart (point X Y stock_pos sq)
open SimplePole (mag)
open AdjacentSplice (Same)
variable {i j : Axis} {A B T U : Point} {x y t u : Value} {k : Int}


def undo : Axis → Axis
  | .east => .east
  | .north => .south
  | .west => .west
  | .south => .north

def next : Axis → Axis
  | .east => .north
  | .north => .west
  | .west => .south
  | .south => .east

def world (t : Value) (i : Axis) :=
  (forward (point t).1 (point t).2 (undo i),cross (point t).1 (point t).2 (undo i))

def At (A B : Point) (i : Axis) (T : Point) :=
  Readout (front A B i) (lateral A B i) T

theorem global_snap (hk : 0<k) (c : At A B i T) (s : Snap (2*(8*k)) T t) :
    Snap k A (world t i).1 ∧ Snap k B (world t i).2 := by
  obtain ⟨_,r,q⟩ := c.2 k hk t s
  have p := CircleSigned.nonnegative r
  cases i
  · exact ⟨p,q⟩
  · exact ⟨CircleCover.pullback q,p⟩
  · exact ⟨CircleCover.pullback p,CircleCover.pullback q⟩
  · exact ⟨q,CircleCover.pullback p⟩

def need (k : Int) := 2*(8*(inverseScale k))
theorem need_pos (hk : 0<k) : 0<need k :=
  mulPos (positive 1) (mulPos (positive 7) (CircleSigned.demand_pos (mulPos (positive 1) hk)))

def change (i j : Axis) (t : Value) := lookup (world t i).1 (world t i).2 j

theorem transport (hk : 0<k) (c : At A B i T) (d : At A B j U) (s : Snap (need k) T t) :
    Snap k U (change i j t) := by
  obtain ⟨p,q⟩ := global_snap (CircleSigned.demand_pos (mulPos (positive 1) hk)) c s
  obtain ⟨l,r⟩ := CircleCover.spin j p q
  exact CircleSigned.recover_signed hk d l r

theorem independence (hk : 0<k) (c : At A B i T) (d : At A B j U)
    (s : Snap (2*(8*(2*k))) T t) (r : Snap (2*(8*(2*k))) U u) :
    MovingWindow.Near k (world t i).1 (world u j).1 ∧
    MovingWindow.Near k (world t i).2 (world u j).2 := by
  have a := mulPos (positive 1) hk
  obtain ⟨p,q⟩ := global_snap a c s
  obtain ⟨v,w⟩ := global_snap a d r
  exact ⟨⟨CircleSigned.nearer hk p v,CircleSigned.nearer hk v p⟩,
    CircleSigned.nearer hk q w,CircleSigned.nearer hk w q⟩

theorem quarter (t : Value) (i : Axis) :
    forward (world t i).1 (world t i).2 (next i) = (point t).2 ∧
    cross (world t i).1 (world t i).2 (next i) = neg (point t).1 := by
  cases i <;> dsimp only [world,forward,cross,next,undo]
  all_goals try rw [involution]
  all_goals exact ⟨rfl,rfl⟩

#print axioms global_snap
#print axioms need_pos
#print axioms transport
#print axioms independence
#print axioms quarter
end CircleTransition
