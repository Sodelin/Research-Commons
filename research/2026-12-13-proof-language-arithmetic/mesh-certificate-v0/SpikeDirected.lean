import SpikeHeightBound
set_option autoImplicit false
namespace Spike.Stack.Twin
open ModulusZone (Value)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Supply Family)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open RateGate (Ready)
open CutHost (Point less)
open RealGrid (Tagged)
open MovingWindow (atom)
open WindowSlope (le area)
variable {a b x y d : Value} {k i j : Int} {n m : Nat}
variable {X Y A B T M : Point} {F J : Data} {P Q : Value → Prop} {S : Family}

open RelationalTail (Sep Upper Lower lower_cutoff)
open GaugeLedger (unit)
open MovingSeam (PlusCuts)
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open PiecewiseMesh (pair)
variable {C D : Point} {L R U V W : Family}

namespace Secant
open RealGrid (guess)
open SignedQuotient (rate)
open NamedGraph (Agree)
open MetricChart (Close)
open MovingWindow (Near)
open AdjacentSplice (delta)
variable {H : Point → Family}

namespace Strip
open AdjacentSplice (Same)
open GaugeReplay (carryLe carryAdd)
variable {u v w z : Value}

variable {s : List Band} {b₀ : Band}

open CutHost (rat)
open FamilyFTC (shiftSep)
open GaugeReplay (carrySep)

variable {K : Data} {t : List Band}

namespace Survey
variable {Z : Point}

namespace Directed
open OrientedCut (neg involution)

variable {f : Value → Value}

def Sign (f : Value → Value) := f=id ∨ f=OrientedCut.neg

theorem flip (h : le x y) : le (neg y) (neg x) := by
  dsimp only [le,OrientedCut.neg]
  rw [timesComm _ x.d,timesNeg,timesComm _ y.d,timesNeg,timesComm x.d,timesComm y.d]
  exact negOrder h

theorem Sign.plus (g : Sign f) (a b : Value) : f (add a b) = add (f a) (f b) := by
  rcases g with rfl|rfl
  · rfl
  exact negative _ _

theorem Sign.weight (g : Sign f) (x y v : Value) : f (area x y v) = area x y (f v) := by
  rcases g with rfl|rfl
  · rfl
  dsimp only [area,OrientedCut.neg]
  rw [timesNeg]

theorem cancel (x y : Value) : Same (add (add x y) (neg x)) y := by
  have e (a b : Int) : a+b+ -a=b := by rw [comm a,asc,inverse,Int.add_zero]
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [distributeLeft _ _ x.d, slide x.v,timesComm y.d x.d,timesComm (-x.v),timesNeg,
    timesComm (x.d*y.d) x.v,e,slide y.v,slide y.v,slide x.d,slide x.d,timesComm y.d x.d]

theorem subtract (g : Sign f) (p : le a (f x)) (q : le (f (add x y)) b) :
    le (f y) (add b (neg a)) := by
  rw [g.plus] at q
  exact transV (asle (cancel _ _).symm) (both q (flip p))

-- A ready sibling supplies a common lower baseline, independent of
-- every proposed retagging of the other child and its requested late stage.
theorem baseline (g : Sign f) (r : Ready R) :
    ∃ a, ∀ n, ∃ x, Late R n x ∧ le a (f x) := by
  obtain ⟨p,q,⟨i,hi,l,u⟩,⟨j,hj,m,v⟩,_⟩ := straddle r (positive 0)
  rcases g with rfl|rfl
  · refine ⟨p,?_⟩
    intro n
    obtain ⟨x,t⟩ := r.1 (n+l)
    exact ⟨x,lower_cutoff (Nat.le_add_right _ _) t,
      weak (RelationalTail.pos hi (u _ (lower_cutoff (Nat.le_add_left _ _) t)))⟩
  refine ⟨neg q,?_⟩
  intro n
  obtain ⟨x,t⟩ := r.1 (n+m)
  exact ⟨x,lower_cutoff (Nat.le_add_right _ _) t,
    flip (weak (RelationalTail.pos hj (v _ (lower_cutoff (Nat.le_add_left _ _) t))))⟩

def Billed (F : Data) (f : Value → Value) (k : Int) (X Y : Point) (b : Value) :=
  ∀ R, Mesh F k X Y R → ∃ n, ∀ x, Late R n x → le (f x) b

def Limited (F : Data) (f : Value → Value) (X Y : Point) (d : Value) :=
  ∀ T Z, Tagged X T Y → F T Z → ¬ ∃ n, ∀ v, Late (guess Z) n v → lt d (f v)

theorem budget (b : Value) (o : lt x y) : ∃ d, 0<d.v ∧ lt b (area x y d) := by
  let m := stage b.v.toNat
  have hm : 0<m := positive _
  have h : lt b (atom m) := by
    have w := scale hm (show 1≤b.d from b.pos)
    rw [timesComm _ 1,Int.one_mul] at w
    change b.v*1 < m*b.d
    rw [timesComm _ 1,Int.one_mul]
    exact tri (Stair.next _) w
  let d := atom (m*(y.d*x.d))
  have hd : 0<d.v := mulPos hm (mulPos y.pos x.pos)
  refine ⟨d,hd,TubePatch.smaller h ?_⟩
  have pos : 0<delta y x := (gap _ _).mp o
  have a := rightScale hd (show 1 ≤ delta y x from pos)
  dsimp only [le,area,atom,d]
  dsimp only [d,atom] at a
  rw [timesComm _ 1,Int.one_mul,timesComm _ 1,Int.one_mul]
  rw [Int.one_mul] at a
  exact a

theorem leaf (g : Sign f) (o : less X Y) (s : Fine k X Y) (h : Billed F f k X Y b) :
    ∃ d, 0<d.v ∧ Limited F f X Y d := by
  obtain ⟨q,u,l⟩ := o
  obtain ⟨p,t,v⟩ := X.core.right q u
  obtain ⟨d,dp,w⟩ := budget b t
  refine ⟨d,dp,?_⟩
  rintro T Z j z ⟨n,c⟩
  obtain ⟨m,h⟩ := h _ (.leaf ⟨q,u,l⟩ s j z)
  obtain ⟨x,y,a,r,e,j₁,j₂⟩ := outside (CutHost.asymm (show less X Y from ⟨q,u,l⟩)) m
  obtain ⟨i,v₁⟩ := RealGrid.supply Z (m+n)
  have v₂ := c i (lower_cutoff (Nat.le_add_left _ _) v₁)
  have m₁ := scale_width (weak (CutAudit.separated X.core a v))
    (weak (CutAudit.separated Y.core l r)) dp
  have m₂ := h (area x y i) ⟨m,Nat.le_refl _,x,y,i,j₁,j₂,
    lower_cutoff (Nat.le_add_right _ _) v₁,rfl⟩
  rw [g.weight] at m₂
  exact noLt (transV m₁ (transV (increase e (weak v₂)) m₂)) w

theorem bound (g : Sign f) (h : Mesh F k X Y S) (u : Billed F f k X Y b) :
    ∃ d, 0<d.v ∧ Limited F f X Y d := by
  induction h generalizing b with
  | leaf o q => exact leaf g o q u
  | @join X M Y L R a c l r =>
    obtain ⟨x,left⟩ := baseline g (ready a)
    obtain ⟨y,right⟩ := baseline g (ready c)
    obtain ⟨p,hp,i⟩ := l (b:=add b (neg y)) (by
      intro W w
      obtain ⟨n,e⟩ := u _ (.join w c)
      obtain ⟨v,q,s⟩ := right n
      refine ⟨n,?_⟩
      intro z t
      have m := e _ (PiecewiseMesh.assemble t q)
      rw [symV] at m
      exact subtract g s m)
    obtain ⟨q,hq,j⟩ := r (b:=add b (neg x)) (by
      intro W w
      obtain ⟨n,e⟩ := u _ (.join a w)
      obtain ⟨z,p,t⟩ := left n
      exact ⟨n,fun _ h => subtract g t (e _ (PiecewiseMesh.assemble p h))⟩)
    have merge {d : Value} (l : le p d) (r : le q d) : Limited F f X Y d := by
      rintro T Z t z ⟨n,h⟩
      exact join_miss (M:=M) (fun s => i T Z s z ⟨n,fun _ m => TubePatch.larger l (h _ m)⟩)
        (fun s => j T Z s z ⟨n,fun _ m => TubePatch.larger r (h _ m)⟩) t
    by_cases e : p.v*q.d < q.v*p.d
    · exact ⟨q,hq,merge (weak e) (refl _)⟩
    exact ⟨p,hp,merge (refl _) (order e)⟩

#print axioms flip
#print axioms Sign.plus
#print axioms Sign.weight
#print axioms cancel
#print axioms subtract
#print axioms baseline
#print axioms budget
#print axioms leaf
#print axioms bound
end Directed
end Survey
end Strip
end Secant
end Spike.Stack.Twin
