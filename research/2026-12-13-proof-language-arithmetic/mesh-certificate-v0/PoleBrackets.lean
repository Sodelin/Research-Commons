import PoleIntegral
set_option autoImplicit false
namespace SimplePole
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open PlaneTaylor (pt chain check check_iff)
open SegmentFTC (along)
open SegmentMesh (plus coord)
open AdjacentSplice (Same same_trans)
open PolygonMesh (Path Smooth Chords)
open MixedMesh (stage)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open StepMesh (Grid)
open MovingWindow (atom)
open EndpointMotion (add)
open WindowSlope (le)
open CutAudit (lt)
open GaugeLedger (unit telescope)
variable {c m n k : Int} {u w : Vector} {j : Nat}


open WindowSlope (area)
open AdjacentSplice (delta)
open RelationalTail (Sep)
variable {x y z l r : Value}
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone {z : Value} (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {z : Value} {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h


private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _


private theorem scaleLe (xy : le x y) (lu : le l r) : le (area x y l) (area x y r) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*r.d) ≤ delta y x * (r.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q




private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

theorem eightAdd (a b : Value) : eight (add a b) = add (eight a) (eight b) := by
  have e (a b : Value) : twice (add a b) = add (twice a) (twice b) := exchange a b a b
  unfold eight
  rw [e,e,e]

theorem eightLe (h : le x y) : le (eight x) (eight y) := by
  have u := both h h
  have v := both u u
  exact both v v

private theorem sq {a b : Int} (z : 0≤a) (h : a≤b) : a*a≤b*b := by
  by_cases e : 0<a
  · exact tri (scale e h) (rightScale (show 0<b from tri (show 1≤a from e) h) h)
  rw [anti (order e) z,zeroTimes]
  by_cases f : 0<b
  · exact weak (mulPos f f)
  rw [anti (order f) (tri z h),zeroTimes]
  exact refl _

theorem decreasing (ax : le (atom 0) x) (xy : le x y) :
    le (K y).2 (K x).2 := by
  have z : 0≤x.v := by
    change 0*x.d≤x.v*1 at ax
    rw [zeroTimes,timesComm,Int.one_mul] at ax
    exact ax
  have v := rightScale y.pos z
  rw [zeroTimes] at v
  have q := orderJoin (sq v xy) (refl (x.d*x.d*(y.d*y.d)))
  change y.d*y.d*(x.v*x.v+x.d*x.d) ≤ x.d*x.d*(y.v*y.v+y.d*y.d)
  simp only [distribute,slide,switch,timesComm] at q ⊢
  exact q

def lower8 (x y : Value) := eight (area x y (K y).2)
def upper8 (x y : Value) := eight (area x y (K x).2)

def loSum {x y : Value} (g : Grid k x y) : Value :=
  match g with
  | @Grid.leaf _ x y _ _ => lower8 x y
  | Grid.join g h => add (loSum g) (loSum h)

def hiSum {x y : Value} (g : Grid k x y) : Value :=
  match g with
  | @Grid.leaf _ x y _ _ => upper8 x y
  | Grid.join g h => add (hiSum g) (hiSum h)

theorem cellBounds (ax : le (atom 0) x) (g : Grid k x y) :
    le (area x y (K y).2) (quadrature g).2 ∧ le (quadrature g).2 (area x y (K x).2) := by
  induction g with
  | leaf xy _ => exact ⟨scaleLe xy (decreasing ax xy),refl _⟩
  | @join x y z g h i j =>
    have xy := StepMesh.ordered g
    have yz := StepMesh.ordered h
    have ay := trans ax xy
    obtain ⟨l,u⟩ := i ax
    obtain ⟨s,t⟩ := j ay
    exact ⟨trans (asle (telescope _ _ _ _).symm)
      (both (trans (scaleLe xy (decreasing ay yz)) l) s),
      trans (both u (trans t (scaleLe yz (decreasing ax xy)))) (asle (telescope _ _ _ _))⟩

theorem refine_grid (ax : le (atom 0) x) (g : Grid k x y) (m : Int) :
    ∃ h : Grid m x y, le (loSum g) (eight (quadrature h).2) ∧
      le (eight (quadrature h).2) (hiSum g) := by
  induction g with
  | leaf xy _ =>
    obtain ⟨h⟩ := StepMesh.supply xy m
    obtain ⟨l,u⟩ := cellBounds ax h
    exact ⟨h,eightLe l,eightLe u⟩
  | join g h i j =>
    obtain ⟨a,l,u⟩ := i ax
    obtain ⟨b,s,t⟩ := j (trans ax (StepMesh.ordered g))
    refine ⟨.join a b,?_⟩
    change le (add _ _) (eight (add _ _)) ∧ le (eight (add _ _)) (add _ _)
    rw [eightAdd]
    exact ⟨both l s,both u t⟩

theorem bounds (g : Grid k (atom 0) (atom 1)) :
    ¬Lower imag (hiSum g) ∧ ¬Upper imag (loSum g) := by
  constructor
  · intro e
    obtain ⟨m,p,n,h⟩ := (tests _).1.mp e
    obtain ⟨a,_,u⟩ := refine_grid (refl _) g (stage n)
    exact noLt u (RelationalTail.pos p (h _ ⟨n,Nat.le_refl _,a,rfl⟩))
  intro e
  obtain ⟨m,p,n,h⟩ := (tests _).2.mp e
  obtain ⟨a,l,_⟩ := refine_grid (refl _) g (stage n)
  exact noLt l (RelationalTail.pos p (h _ ⟨n,Nat.le_refl _,a,rfl⟩))

#print axioms eightAdd
#print axioms eightLe
#print axioms decreasing
#print axioms cellBounds
#print axioms refine_grid
#print axioms bounds

def span (x y : Value) : Value := ⟨delta y x,y.d*x.d,mulPos y.pos x.pos⟩

theorem rectangle (x y l u : Value) :
    Same (area x y u) (add (area x y l) (area l u (span x y))) := by
  dsimp only [Same,add,AdjacentSplice.plus,area,span]
  have e : u.v*l.d = l.v*u.d + delta u l := by
    unfold delta
    rw [Int.sub_eq_add_neg,comm (u.v*l.d),←asc,inverse,comm,Int.add_zero]
  have q := congrArg (fun s => s*(delta y x*(y.d*x.d*(y.d*x.d*(u.d*l.d))))) e
  dsimp only at q
  simp only [distribute,distributeLeft,slide,timesComm,switch] at q ⊢
  exact q

theorem span_bound (hk : 0<k) (f : ¬Sep k x y) : le (span x y) (unit hk) := by
  change delta y x*k ≤ 1*(y.d*x.d)
  rw [timesComm,Int.one_mul,timesComm y.d]
  exact order (fun h => f (weak h))

theorem gap_grid (hk : 0<k) (ax : le (atom 0) x) (g : Grid k x y) :
    le (hiSum g) (add (loSum g) (eight (area (K y).2 (K x).2 (unit hk)))) := by
  induction g with
  | @leaf x y xy fine =>
    change le (eight _) (add (eight _) (eight _))
    rw [←eightAdd]
    apply eightLe
    exact trans (asle (rectangle x y _ _))
      (monotone _ (scaleLe (decreasing ax xy) (span_bound hk fine)))
  | @join x y z g h i j =>
    have q := both (i ax) (j (trans ax (StepMesh.ordered g)))
    rw [exchange, sym (eight _) (eight _),←eightAdd] at q
    exact trans q (monotone _ (eightLe (asle (telescope _ _ _ _))))

theorem doubleCode (x : Value) :
    Same (twice x) ⟨2*x.v,x.d,x.pos⟩ := by
  change (x.v*x.d+x.v*x.d)*x.d=(2*x.v)*(x.d*x.d)
  rw [show (2:Int)=1+1 from rfl,distributeLeft 1 1,Int.one_mul,distributeLeft]
  rw [slide,distributeLeft]

theorem eightCode (x : Value) :
    Same (eight x) ⟨8*x.v,x.d,x.pos⟩ := by
  let v (a : Value) : Value := ⟨2*a.v,a.d,a.pos⟩
  have d {a b : Value} (e : Same a b) : Same (twice a) (v b) :=
    same_trans (GaugeReplay.carryAdd e e) (doubleCode b)
  have c := d (d (doubleCode x))
  dsimp only [v] at c
  rw [←slide 2 2,←slide] at c
  exact c

def error4 (hk : 0<k) : Value := ⟨4,k,hk⟩

theorem gap4 (hk : 0<k) (g : Grid k (atom 0) (atom 1)) :
    le (hiSum g) (add (loSum g) (error4 hk)) := by
  apply trans (gap_grid hk (refl _) g)
  apply monotone
  apply asle
  apply same_trans (eightCode _)
  change 8*k=4*(2*k)
  rw [←slide];rfl

theorem narrow8 (hk : 0<k) (g : Grid (8*k) (atom 0) (atom 1)) :
    ¬Sep k (loSum g) (hiSum g) := by
  intro bad
  have f := CutMesh.right hk (gap4 (mulPos (positive 7) hk) g) bad
  let x := loSum g
  change x.d*(x.d*(8*k))≤k*((x.v*(8*k)+4*x.d)*x.d-x.v*(x.d*(8*k))) at f
  rw [distributeLeft,slide,timesComm (8*k) x.d,Int.sub_eq_add_neg,comm (_+_) (-_),
      ←asc,comm (-_),inverse,comm,Int.add_zero] at f
  have c : 8*(k*(x.d*x.d))≤4*(k*(x.d*x.d)) := by
    simp only [slide,switch,timesComm] at f ⊢
    exact f
  have t := ltScale (mulPos hk (mulPos x.pos x.pos)) (show (4:Int)<8 by decide)
  rw [timesComm _ 4,timesComm _ 8] at t
  exact noLt c t

#print axioms rectangle
#print axioms span_bound
#print axioms gap_grid
#print axioms eightCode
#print axioms gap4
#print axioms narrow8
end SimplePole
