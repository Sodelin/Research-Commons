import ChartOrder
import TurnDecode
import CleanCut
set_option autoImplicit false
namespace RealTurn
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Supply Cauchy Late Family Lower Upper)
open CutHost (Point rat)
open CircleSigned (Snap Domain Valid Norm)
open ChartChord (Site Seen SameSite)
open CircleChart (Vertex UnitVertex sq)
open MovingWindow (atom)
open TurnPair (product)
open EndpointMotion (add)
open OrientedCut (neg)
open MixedMesh (stage)
variable {P Q R S : Site} {A B C D : Vertex} {k n : Int} {x y z w : Value}

def Circle (P : Site) := Domain P.x ∧ Domain P.y ∧ Norm P.x P.y
def Sample (k : Int) (P : Site) (A : Vertex) := UnitVertex A ∧ Seen k P A
def Dense (P : Site) := ∀ k : Int, 0<k → ∃ A, Sample k P A

def coord (b : Bool) (A : Vertex) : Value :=
  ⟨if b then A.num.2 else A.num.1,A.den,A.pos⟩

theorem valid (e : UnitVertex A) (b : Bool) : Valid (coord b A) := by
  have f : sq (coord b A).v≤sq A.den := by
    rw [←e]
    cases b
    · have h := orderJoin (refl (sq A.num.1)) (CircleChart.nn A.num.2)
      rw [Int.add_zero] at h
      exact h
    have h := orderJoin (CircleChart.nn A.num.1) (refl (sq A.num.2))
    rw [comm 0,Int.add_zero] at h
    exact h
  have g : sq (-(coord b A).v) ≤ sq A.den := by
    rw [sq,timesNeg,timesComm (-_),timesNeg,Int.neg_neg]
    exact f
  have h := negOrder (CircleChart.sq_le (weak A.pos) g)
  rw [Int.neg_neg] at h
  exact CircleSigned.valid_iff.mpr ⟨h,CircleChart.sq_le (weak A.pos) f⟩

theorem unit (a : UnitVertex A) (b : UnitVertex B) : UnitVertex (product A B) := by
  change TurnPair.norm (TurnPair.compose A.num B.num) = sq (A.den*B.den)
  change TurnPair.norm A.num = sq A.den at a
  change TurnPair.norm B.num = sq B.den at b
  rw [TurnPair.norm_compose,a,b]
  exact CircleChart.mix _ _ _ _

private theorem same (x y : Value) : CircleCartesian.times x y=ChartOrder.prod x y := by
  dsimp only [CircleCartesian.times,WindowSlope.area,AdjacentSplice.delta,atom,ChartOrder.prod]
  congr 1
  · rw [timesComm x.v,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [timesComm x.d,Int.one_mul]

theorem exact_norm (e : UnitVertex A) :
    AdjacentSplice.Same (CircleCartesian.norm (coord false A) (coord true A)) (atom 1) := by
  rw [CircleCartesian.norm,same,same]
  change (A.num.1*A.num.1*(A.den*A.den)+A.num.2*A.num.2*(A.den*A.den))*1=
    1*(A.den*A.den*(A.den*A.den))
  rw [timesComm _ 1,Int.one_mul,Int.one_mul,←distributeLeft]
  exact congrArg (fun v => v*(A.den*A.den)) e

theorem dense (p : Circle P) : Dense P := by
  obtain ⟨c⟩ := ChartChord.cover p.1 p.2.1 p.2.2
  intro k hk
  obtain ⟨A,a⟩ := ChartChord.supply c hk
  refine ⟨A,?_,ChartChord.world hk a⟩
  obtain ⟨_,_,rfl⟩ := a
  exact CircleChart.vertex_unit _ _

theorem circle (p : Dense P) : Circle P := by
  refine ⟨CircleSigned.admissible ?_,CircleSigned.admissible ?_,?_⟩
  · intro k h
    obtain ⟨_,_,x,_⟩ := p k h
    exact ⟨_,x⟩
  · intro k h
    obtain ⟨_,_,_,y⟩ := p k h
    exact ⟨_,y⟩
  intro k h
  have j := mulPos (positive 1) h
  have d := CircleSigned.demand_pos j
  obtain ⟨A,a,u,v⟩ := p _ d
  have e := exact_norm a
  have l : WindowSlope.le (CircleCartesian.norm (coord false A) (coord true A)) (atom 1) :=
    by unfold WindowSlope.le; rw [e]; exact refl _
  have r : WindowSlope.le (atom 1) (CircleCartesian.norm (coord false A) (coord true A)) :=
    by unfold WindowSlope.le; rw [e]; exact refl _
  refine ⟨_,d,?_⟩
  intro x y f g
  exact ⟨fun z => CircleCompletion.joinNear (CircleSigned.square_gap j f u) (CircleSigned.square_gap j g v)
    (CutMesh.right h r z),fun z => CircleCompletion.joinNear (CircleSigned.square_gap j u f)
      (CircleSigned.square_gap j v g) (CutMesh.left h l z)⟩

theorem unique (e : ∀ k : Int, 0<k → ∃ A, Seen k P A ∧ Seen k Q A) : SameSite P Q := by
  have h {X Y : Point} (f : ∀ k : Int, 0<k → ∃ x, Snap k X x ∧ Snap k Y x) :
      ¬CutHost.less X Y := by
    intro s
    obtain ⟨k,a,g⟩ := ChartOrder.apart s
    obtain ⟨x,r,t⟩ := f _ a
    exact noLt (refl _) (RelationalTail.pos a (g _ _ r t))
  constructor <;> apply CutHost.tight <;> apply h <;> intro k hk <;>
    obtain ⟨_,⟨u,v⟩,s,t⟩ := e _ hk
  · exact ⟨_,u,s⟩
  · exact ⟨_,s,u⟩
  · exact ⟨_,v,t⟩
  exact ⟨_,t,v⟩

#print axioms valid
#print axioms unit
#print axioms exact_norm
#print axioms dense
#print axioms circle
#print axioms unique
end RealTurn
