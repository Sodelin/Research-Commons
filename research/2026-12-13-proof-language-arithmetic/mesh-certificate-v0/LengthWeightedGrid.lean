import VanishingGridBudgets
set_option autoImplicit false
namespace LengthWeightedGrid
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point)
open AdjacentSplice (Same delta same_trans)
open NamedGraph (Agree)
open WindowSlope (area le)
open CutAudit (lt)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open EndpointMotion (add)
open TiledRateBudget (Budget)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open RealWindow (Span readings)
open IntrinsicDirectedAnchor (intrinsic)
variable {a b c d e f x y z M : Value} {G H : Graph}

inductive Grid (G H : Graph) (k : Int) (M : Value) : Value → Value → Prop
  | leaf {x y} : lt x y → (¬Sep k x y) →
      Budget (area x y M) (ordinary G x y) (ordinary H x y) → Grid G H k M x y
  | join {x y z} : Grid G H k M x y → Grid G H k M y z → Grid G H k M x z

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)



theorem enlarge {L R : RelationalTail.Family} {u v : Value} (b : Budget u L R) (uv : le u v) :
    Budget v L R := by
  have one {A B : RelationalTail.Family} (q : RelationalTail.Below A (PiecewiseMesh.pair B (NamedGraph.constant u))) :
      RelationalTail.Below A (PiecewiseMesh.pair B (NamedGraph.constant v)) := by
    intro j hj
    obtain ⟨n,h⟩ := q j hj
    refine ⟨n,?_⟩
    rintro x _ hx ⟨i,ni,w,_,hw,⟨l,li,rfl⟩,rfl⟩ bad
    have z := RelationalTail.lower_cutoff ni hw
    exact h x _ hx (PiecewiseMesh.assemble z ⟨n,Nat.le_refl _,rfl⟩) (CutMesh.left hj (monotone w uv) bad)
  exact ⟨one b.1,one b.2⟩

theorem leaf_bounded {k : Int} {v : Value} (xy : lt x y) (fine : ¬Sep k x y)
    (budget : Budget v (ordinary G x y) (ordinary H x y)) (bound : le v (area x y M)) : Grid G H k M x y :=
  .leaf xy fine (enlarge budget bound)

private theorem area_nonneg (xy : lt x y) (p : 0≤M.v) : le (atom 0) (area x y M) := by
  have h : 0<delta y x := (gap _ _).mp xy
  have q := scale h p
  dsimp only [le,atom,area]
  rw [zeroTimes,timesComm (_*_) 1,Int.one_mul]
  rwa [Int.mul_zero] at q

theorem exact_total {k : Int} (p : 0≤M.v) (s : Grid G H k M x y) :
    ∃ v, VanishingGridBudgets.Grid G H k x y v ∧ Same v (area x y M) := by
  induction s with
  | leaf a f h => exact ⟨_,.leaf a f (area_nonneg a p) h,rfl⟩
  | join p q hp hq =>
    obtain ⟨u,h,a⟩ := hp
    obtain ⟨v,k,b⟩ := hq
    exact ⟨add u v,.join h k,same_trans (GaugeReplay.carryAdd a b) (GaugeLedger.telescope _ _ _ _)⟩

def inverse_rank (m : Int) (hm : 0<m) : Value := ⟨1,m,hm⟩
def required (a b : Value) (j : Int) : Int := j*delta b a+1

theorem required_pos (ab : lt a b) {j : Int} (hj : 0<j) : 0<required a b j :=
  tri (mulPos hj ((gap _ _).mp ab)) ((FiniteModulusSum.int_sum _ _
    (mulPos hj ((gap _ _).mp ab)) (positive 0)).1)

theorem whole_small (ab : lt a b) {j : Int} (hj : 0<j) :
    ¬Sep j (atom 0) (area a b (inverse_rank (required a b j) (required_pos ab hj))) := by
  intro bad
  dsimp only [RelationalTail.Sep,atom,area,inverse_rank] at bad
  rw [Int.one_mul,zeroTimes,timesComm (delta b a) 1,Int.one_mul,timesComm (delta b a) 1,Int.one_mul] at bad
  have t (u : Int) : u-0=u := by rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [t] at bad
  have z : (1:Int)≤b.d*a.d := mulPos b.pos a.pos
  have q := rightScale (required_pos ab hj) z
  rw [Int.one_mul] at q
  exact noLt (tri q bad) (show j*delta b a < required a b j from refl _)

def Cofinal (G H : Graph) (a b : Value) :=
  ∀ (k m : Int) (_ : 0<k) (hm : 0<m), Grid G H k (inverse_rank m hm) a b

theorem vanishing (ab : lt a b) (s : Cofinal G H a b) : VanishingGridBudgets.Cofinal G H a b := by
  intro k j hk hj
  let m := required a b j
  let hp := required_pos ab hj
  obtain ⟨v,gr,e⟩ := exact_total (show (0:Int)≤1 from weak (positive 0)) (s k m hk hp)
  exact ⟨v,gr,fun bad=>whole_small ab hj (GaugeReplay.carrySep rfl e bad)⟩

theorem represented (g : Integrates G a b) (h : Integrates H a b) (s : Cofinal G H a b)
    {X Y : Point} (xy : Span a b X Y) : Agree (readings G a b X Y) (readings H a b X Y) :=
  VanishingGridBudgets.represented g h (vanishing (OrdinaryTag.supply.mp g.1).1 s) xy

theorem intrinsic_agree (g : Integrates G a b) (h : Integrates H a b) (s : Cofinal G H a b)
    {X Y : Point} (x : Inside a b X) (y : Inside a b Y) : Agree (intrinsic G x y) (intrinsic H x y) :=
  IntrinsicWindowTransport.same_window g h
    (VanishingGridBudgets.rational g h (vanishing (OrdinaryTag.supply.mp g.1).1 s)) x y

#print axioms enlarge
#print axioms leaf_bounded
#print axioms exact_total
#print axioms required_pos
#print axioms whole_small
#print axioms vanishing
#print axioms represented
#print axioms intrinsic_agree
end LengthWeightedGrid
