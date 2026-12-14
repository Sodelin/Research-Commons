import CircleAxis
import HemisphereReadout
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

open CircleSigned (sample trim square_gap Readout)
open CircleCompletion (joinNear)

theorem norm32 (a : Domain A) (b : Domain B) (h : Norm A B)
    (r : Snap 32 A x) (s : Snap 32 B y) :
    MovingWindow.Near 2 (norm x y) (atom 1) := by
  obtain ⟨n,p,t⟩ := h 4 (positive 3)
  obtain ⟨m,u,v⟩ : ∃ m : Int, 32≤m ∧ n≤m := by
    by_cases e : 32<n
    · exact ⟨_,weak e,refl _⟩
    exact ⟨_,refl _,order e⟩
  obtain ⟨i,g⟩ := sample a (tri p v)
  obtain ⟨j,f⟩ := sample b (tri p v)
  have w := t _ _ (trim p v g) (trim p v f)
  have l := trim (show (0:Int)<32 from positive 31) u g
  have q := trim (show (0:Int)<32 from positive 31) u f
  have e : (0:Int)<8 := positive 7
  constructor
  · intro d
    exact joinNear (k:=4) (square_gap e r l) (square_gap e s q)
      ((RelationalTail.split d (norm i j)).resolve_right w.1)
  intro d
  exact joinNear (k:=4) (square_gap e l r) (square_gap e q s)
    ((RelationalTail.split d (norm i j)).resolve_left w.2)

def Chart (A B : Point) (i : Axis) := Safe A B i ∧
   (∀ n, 8≤n → ∀ w, Observe n (front A B i) w → 10*w.d < 8*(w.d+w.v)) ∧
    ∃ T, Readout (front A B i) (lateral A B i) T ∧
      ∀ U, Readout (front A B i) (lateral A B i) U → CutHost.Same T U

theorem chosen (a : Domain A) (b : Domain B) (h : Norm A B)
    (r : Snap 32 A x) (s : Snap 32 B y) :
    Chart A B (axis x y) := by
  have e : (8:Int)≤32 := by decide
  have o := select (norm32 a b h r s) (A:=A) (B:=B)
    (trim (positive 7) e r).2.2 (trim (positive 7) e s).2.2
  have f := safe_of a b h _ o
  exact ⟨f,fun _ t _ w => (margin o t w).2,CircleSigned.full_range.mp f.2⟩

theorem total (a : Domain A) (b : Domain B) (h : Norm A B) : ∃ i, Chart A B i := by
  obtain ⟨_,r⟩ := sample a (show (0:Int)<32 from positive 31)
  obtain ⟨_,s⟩ := sample b (show (0:Int)<32 from positive 31)
  exact ⟨_,chosen a b h r s⟩

#print axioms norm32
#print axioms chosen
#print axioms total

def P : Value := ⟨33,65,positive 64⟩
def Q : Value := ⟨56,65,positive 64⟩
def half : Value := ⟨1,2,positive 1⟩
theorem witness : Norm (rat P) (rat Q) := by
  apply CircleSigned.norm_limit
  intro k hk
  refine ⟨33,56,65,positive 64,CircleCompletion.fix hk (by unfold le;decide) (by unfold le;decide),
    CircleSigned.fix hk (by unfold le;decide) (by unfold le;decide),?_⟩
  unfold CircleCartesian.Residual
  rw [show CircleCartesian.err 33 56 65=0 from rfl,Int.neg_zero,Int.mul_zero]
  exact ⟨positive 4224,positive 4224⟩

-- Two valid pairs at precisely the same stage yield different certified
-- rotations for the same unit point. Neither rotation is canonical.
theorem overlap : Snap 32 (rat P) P ∧ Snap 32 (rat P) half ∧ Snap 32 (rat Q) Q ∧
    axis P Q=Axis.east ∧ axis half Q=Axis.north ∧
    Chart (rat P) (rat Q) Axis.east ∧ Chart (rat P) (rat Q) Axis.north := by
  have p : Snap 32 (rat P) P := CircleSigned.fix (positive 31)
    (by unfold le;decide) (by unfold le;decide)
  have q : Snap 32 (rat Q) Q := CircleSigned.fix (positive 31)
    (by unfold le;decide) (by unfold le;decide)
  have a : Domain (rat P) := ⟨CircleCompletion.weaken p.1,CircleCompletion.weaken p.2.1⟩
  have b : Domain (rat Q) := ⟨CircleCompletion.weaken q.1,CircleCompletion.weaken q.2.1⟩
  have t : Snap 32 (rat P) half := by
    refine ⟨by unfold le;decide,by unfold le;decide,
      ⟨⟨51,100,positive 99⟩,?_,?_⟩,⟨49,100,positive 99⟩,?_,?_⟩
    · change 33*100<(51:Int)*65
      decide
    · unfold RelationalTail.Sep;decide
    · change 49*65<(33:Int)*100
      decide
    unfold RelationalTail.Sep;decide
  exact ⟨p,t,q,rfl,rfl,chosen a b witness p q,chosen a b witness t q⟩

#print axioms witness
#print axioms overlap
#eval axis P Q
#eval axis half Q
end CircleCover
