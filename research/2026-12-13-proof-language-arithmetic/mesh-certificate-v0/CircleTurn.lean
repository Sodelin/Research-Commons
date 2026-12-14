import CircleLedger
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Sep Lower Upper Family Supply Late Cauchy)
open MixedMesh (stage)
open StepMesh (Grid)
open WindowSlope (le)
open EndpointMotion (add)
open SimplePole (imag mag loSum hiSum narrow8 bounds)
open CutAudit (lt)
variable {k : Int} {x y z l u v w : Value} {i j : Nat}


def score (x : Value) := add (add (add x x) x) x

-- Each edge credit is 4 times a nonnegative rational lower length.
-- A closing straight chord may skip the starting axis, like any other.
def TurnBelow (q : Value) :=
  ∃ i x j y u l, Route 0 (atom 0) i x ∧ Polygon i x j y u ∧
    Route j y 3 (atom 1) ∧ Bottom (vertex j y) (vertex i x) l ∧ le (score q) (add u l)

theorem around : vertex 4 (atom 0) = vertex 0 (atom 0) := rfl

theorem insert_all (e : TurnBelow x) (k : Int) :
    ∃ v, Done k 3 v ∧ ∃ g : Grid k (atom 0) (atom 1), le (score x) (add v (hiSum g)) := by
  obtain ⟨i,r,j,t,u,l,p,m,s,h,q⟩ := e
  obtain ⟨a,ap,f⟩ := insert p (start k)
  rw [sym (atom 0),plus_zero] at f
  obtain ⟨b,bp,v,d,g,w⟩ := insert s (run m f)
  have r' := triangle bp (seam_top 3)
  rw [plus_zero,around] at r'
  have c := dominate h (triangle r' ap)
  have t := trans q (monotone u c)
  rw [commute] at t
  exact ⟨v,d,g,trans t w⟩
  where commute {u b a : Value} : add u (add b a)=add (add a u) b := by
          rw [←assoc,sym,←assoc]

private theorem inc (x : Value) (h : lt y z) : lt (add x y) (add x z) := by
  dsimp only [lt,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  have e := ltScale (mulPos x.pos x.pos) h
  rw [timesComm,timesComm (x.d*x.d)] at e
  have a {m n : Int} (e : m<n) (t : Int) : t+m<t+n := by
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
    exact (gap _ _).mp e
  exact a e _

def iter (x : Value) : Nat → Value
  | 0 => atom 0
  | n+1 => add (iter x n) x

theorem no_above (e : TurnBelow x) : ¬ Upper imag x := by
  intro t
  obtain ⟨k,h,n,r⟩ := (tests x).2.mpr t
  have f (g : Grid (8*stage n) (atom 0) (atom 1)) : lt (hiSum g) x := by
    have d := lengths (refl _) g
    exact RelationalTail.pos h (r _ ⟨n,Nat.le_refl _,g,_,_,d,intersect d d,refl _,narrow8 (positive n) g⟩)
  have b {i : Nat} {l : Value} (d : Done (8*stage n) i l) : le l (iter x i) := by
    induction d with
    | zero => exact refl _
    | more _ g q => exact both q (weak (f g))
  obtain ⟨v,e,d,l⟩ := insert_all e (8*stage n)
  have u := b e
  change le v (add (add (add (atom 0) x) x) x) at u
  rw [sym (atom 0),plus_zero] at u
  rw [sym _ (hiSum d)] at l
  have q := trans l (monotone (hiSum d) u)
  rw [sym (hiSum d)] at q
  exact noLt q (inc _ (f d))


theorem part {g : Grid k x y} (h : Length g l u) (ax : le (atom 0) x)
    (yb : le y (atom 1)) (i : Nat) : Polygon i x i y l := by
  induction h with
  | leaf d => exact .edge (.part ax (by assumption) yb) (leaf_bottom d i)
  | @join x y z g h _ _ _ _ _ _ a b =>
    exact .join (a ax (trans (StepMesh.ordered h) yb)) (b (trans ax (StepMesh.ordered g)) yb)

theorem axis_zero (i : Nat) : Bottom (vertex i (atom 1)) (vertex (i+1) (atom 0)) (atom 0) := by
  refine ⟨refl 0,?_⟩
  dsimp only [vertex,sqGap]
  rw [←(seam i).1,←(seam i).2,diag,diag]
  unfold sq atom
  dsimp only
  rw [zeroTimes,zeroTimes,Int.add_zero,Int.mul_zero,zeroTimes]
  exact refl _

theorem bridge (i : Nat) : Polygon i (atom 1) (i+1) (atom 0) (atom 0) :=
  Polygon.edge (.axis i) (axis_zero i)

theorem complete {g : Grid k (atom 0) (atom 1)} (h : Length g l u) : TurnBelow l := by
  have p (i : Nat) := part h (refl _) (refl _) i
  have a := Polygon.join (p 0) (bridge 0)
  rw [plus_zero] at a
  have b := Polygon.join (a.join (p 1)) (bridge 1)
  rw [plus_zero] at b
  have c := Polygon.join (b.join (p 2)) (bridge 2)
  rw [plus_zero] at c
  have d := c.join (p 3)
  have t : le (atom 0) (atom 1) := weak (positive 0)
  refine ⟨0,atom 0,3,atom 1,_,atom 0,.part (refl _) (refl _) t,d,
    .part t (refl _) (refl _),?_,by rw [plus_zero];exact refl _⟩
  exact axis_zero 3

theorem polygon_supremum (p : Value) :
    Lower imag p ↔ ∃ q, TurnBelow q ∧ lt p q := by
  constructor
  · intro e
    obtain ⟨k,h,n,t⟩ := (tests p).1.mpr e
    obtain ⟨g⟩ := StepMesh.supply (show le (atom 0) (atom 1) from weak (positive 0)) (8*stage n)
    have d := lengths (refl _) g
    have r : Late readings n (loSum g) := ⟨n,Nat.le_refl _,g,_,_,d,refl _,intersect d d,narrow8 (positive n) g⟩
    exact ⟨_,complete d,RelationalTail.pos h (t _ r)⟩
  rintro ⟨q,e,r⟩
  obtain ⟨s,c⟩ := (PolygonChord.polygon _ SimplePole.ready (-1) false).1
  exact (RelationalTail.located s c r).resolve_right (no_above e)

#print axioms insert_all
#print axioms no_above
#print axioms part
#print axioms bridge
#print axioms complete
#print axioms polygon_supremum
end CircleChart
