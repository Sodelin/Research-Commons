import SimpleSquare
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



def half : Value := ⟨1,2,positive 1⟩
theorem lowK (ax : le (atom 0) x) (xb : le x (atom 1)) : le half (K x).2 := by
  have m : x.v≤x.d := by
    change x.v*1≤1*x.d at xb
    rw [timesComm,Int.one_mul,Int.one_mul] at xb
    exact xb
  have z : 0≤x.v := by
    change 0*x.d≤x.v*1 at ax
    rw [zeroTimes,timesComm,Int.one_mul] at ax
    exact ax
  have u : x.v*x.v≤x.d*x.d := by
    by_cases p : 0<x.v
    · exact tri (scale p m) (rightScale x.pos m)
    rw [anti (order p) z,zeroTimes]
    exact weak (mulPos x.pos x.pos)
  change 1*(x.v*x.v+x.d*x.d)≤x.d*x.d*2
  rw [Int.one_mul,timesComm _ 2,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  exact orderJoin u (refl _)

theorem low (g : Grid k x y) (ax : le (atom 0) x) (yb : le y (atom 1)) :
    le (area x y half) (quadrature g).2 := by
  induction g with
  | leaf xy _ => exact scaleLe xy (lowK ax (trans xy yb))
  | join g h l q =>
    exact trans (asle (GaugeLedger.telescope _ _ _ half).symm)
      (both (l ax (trans (StepMesh.ordered h) yb)) (q (trans ax (StepMesh.ordered g)) yb))

def twice (x : Value) := add x x
def eight (x : Value) := twice (twice (twice x))

def integral : Family := fun n z =>
  ∃ g : Grid (stage n) (atom 0) (atom 1), z=eight (quadrature g).2
def imag := PolygonChord.sums (-1) false square

theorem supplied : Supply integral := by
  intro n
  obtain ⟨g⟩ := StepMesh.supply (show le (atom 0) (atom 1) from weak (positive 0)) (stage n)
  exact ⟨_,n,Nat.le_refl _,g,rfl⟩

theorem transport (h : Late integral j z) : ∃ x, Late imag j x ∧ Same x z := by
  obtain ⟨_,nj,g,rfl⟩ := h
  obtain ⟨x,e,f⟩ := grid g false
  exact ⟨x,RelationalTail.lower_cutoff nj e,f⟩

theorem cauchy : Cauchy integral := by
  intro k hk
  obtain ⟨n,h⟩ := (PolygonChord.polygon square ready (-1) false).1.2 k hk
  refine ⟨n,?_⟩
  intro x y l r e
  obtain ⟨_,a,p⟩ := transport l
  obtain ⟨_,b,q⟩ := transport r
  exact h _ _ a b (GaugeReplay.carrySep q.symm p.symm e)

theorem tests (p : Value) :
    (Lower imag p ↔ Lower integral p) ∧ (Upper imag p ↔ Upper integral p) := by
  obtain ⟨s,c⟩ := (PolygonChord.polygon square ready (-1) false).1
  apply FixedSorted.both s supplied
  apply (RelationalTail.same_iff s supplied c cauchy).mpr
  apply JoinAudit.exact_enough s supplied c cauchy
  intro n
  obtain ⟨x,h⟩ := supplied n
  obtain ⟨y,r,e⟩ := transport h
  exact ⟨y,x,r,h,e⟩

theorem positive_imag : Lower imag (atom 3) := by
  apply (tests _).1.mpr
  refine ⟨1,positive 0,0,?_⟩
  rintro z ⟨_,_,g,rfl⟩
  have q := low g (refl _) (refl _)
  have p := both q q
  have f := both p p
  have l := both f f
  let t := eight (quadrature g).2
  have e : le (atom 4) t := trans
    (show le (atom 4) (eight (area (atom 0) (atom 1) half)) by unfold le;decide) l
  change 4*t.d≤t.v*1 at e
  have r := orderJoin e (refl (-(3*t.d)))
  rw [show (4:Int)=1+3 from rfl,distributeLeft,asc,PairArithmetic.inverse,Int.add_zero] at r
  change 1*t.d≤1*(t.v*1-3*t.d)
  rw [Int.one_mul (_-_)]
  exact r

#print axioms low
#print axioms supplied
#print axioms cauchy
#print axioms tests
#print axioms positive_imag
end SimplePole
