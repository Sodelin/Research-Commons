import ChordReflection
import RationalAnchor
import PlanarDivision
set_option autoImplicit false
namespace PrimitiveChord
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul)
open SegmentFTC (Field Hits along weight proj)
open SegmentMesh (coord plus)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower Upper Late Sep)
open CutAudit (lt)
open WindowSlope (le)
open StepMesh (Grid)
open MixedMesh (base stage)
open RationalDensity (Uniform)
open RateGate (Ready)
open EndpointMotion (add)
open MovingWindow (Near)
open PiecewiseMesh (pair)
open AdjacentSplice (Same)
variable {a b c t x y : Value} {z w u v j : Vector} {s k : Int} {i : Bool} {n : Nat}


open OrientedCut (neg)
open AdjacentSplice (same_trans)
open SegmentFTC (diffV cell)
open PlanarAlgebra (R I A B D pack)
open SeamSpike (aug Bounded)
open FreeSeam (Block glue)
open GaugeReplay (carryAdd)

open PolygonMesh (Path ordered aligned Smooth)
open WindowSlope (area)
open GaugeLedger (unit telescope)
open GaugeReplay (carryLe)
open AdjacentSplice (delta)
variable {l r o q : Value} {j' : Int} {P : Path a b z w} {H : Vector → Value}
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

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]


def gapV (H : Vector → Value) (u v : Vector) := add (H v) (neg (H u))

-- The error allowance scales with parameter length, never leaf count.
def Error {j : Int} (hj : 0<j) (x y target sample : Value) :=
  le target (add sample (area x y (unit hj))) ∧ le sample (add target (area x y (unit hj)))

theorem merge {hj : 0<j'} (f : Error hj a b l r) (g : Error hj b c o q) :
    Error hj a c (add l o) (add r q) := by
  have e := telescope a b c (unit hj)
  constructor
  · have t := both f.1 g.1
    rw [exchange] at t
    exact carryLe rfl (carryAdd rfl e) t
  have t := both f.2 g.2
  rw [exchange] at t
  exact carryLe rfl (carryAdd rfl e) t

theorem glue {hj : 0<j'} (e : Same (H u) (H v))
    (f : Error hj a b (gapV H z u) l) (g : Error hj b c (gapV H v w) r) :
    Error hj a c (gapV H z w) (add l r) := by
  have m := merge f g
  have h := CrossingChord.undo e (H z) (H w)
  exact ⟨carryLe h rfl m.1,carryLe rfl (carryAdd h rfl) m.2⟩

-- One admissible field sample per cell suffices. Nothing here assumes a
-- limit of sums, or that every tag has the same local remainder.
def Local (s : Int) (i : Bool) (H : Vector → Value) (a b : Value) (F : Field) (p v : Vector) :=
  ∀ j : Int, ∀ hj : 0<j, ∀ n : Nat, ∃ m : Nat, n≤m ∧
    ∀ x y, le a x → le x y → le y b → ¬Sep (stage m) x y →
    ∃ t h, le a t ∧ le t b ∧ F (along p v t) h ∧
      (∀ r, le x r → le r y → Near (stage m) r t) ∧
      Error hj x y (gapV H (along p v x) (along p v y))
        (coord i (mul s h (diffV (along p v y) (along p v x))))

def Receipt (s : Int) (i : Bool) (H : Vector → Value) :
    {a b : Value} → {z w : Vector} → Path a b z w → Prop
  | a,b,_,_,.edge _ F p v => Local s i H a b F p v
  | _,_,_,_,@Path.join _ _ _ _ u v _ P Q _ =>
    Receipt s i H P ∧ Receipt s i H Q ∧ Same (H u) (H v)

private theorem joinCoord (u v : Vector) (i : Bool) :
    coord i (plus u v) = add (coord i u) (coord i v) := by cases i <;> rfl

theorem edge {F : Field} {p : Vector} (ab : lt a b) (f : Local s i H a b F p v)
    (hj : 0<j') (n : Nat) :
    ∃ x, Late (SegmentMesh.sums s F p v a b i) n x ∧
      Error hj a b (gapV H (along p v a) (along p v b)) x := by
  obtain ⟨m,nm,h⟩ := f _ hj n
  have run {x y : Value} (g : Grid (stage m) x y) (ax : le a x) (yb : le y b) :
      ∃ u, SegmentMesh.Read s F p v a b g u ∧
         Error hj x y (gapV H (along p v x) (along p v y)) (coord i u) := by
    induction g with
    | leaf xy fine =>
      obtain ⟨_,_,l,r,t,c,e⟩ := h _ _ ax xy yb fine
      exact ⟨_,.leaf l r t c,e⟩
    | join g j l r =>
      obtain ⟨_,e,f⟩ := l ax (trans (StepMesh.ordered j) yb)
      obtain ⟨_,p,q⟩ := r (trans ax (StepMesh.ordered g)) yb
      refine ⟨_,.join e p,?_⟩
      rw [joinCoord]
      exact glue rfl f q
  obtain ⟨g⟩ := StepMesh.supply (weak ab) (stage m)
  obtain ⟨_,e,t⟩ := run g (refl _) (refl _)
  exact ⟨_,⟨m,nm,g,_,e,rfl⟩,t⟩

theorem compile (f : Receipt s i H P) (hj : 0<j') (n : Nat) :
    ∃ x, Late (aligned s i P) n x ∧ Error hj a b (gapV H z w) x := by
  induction P with
  | edge ab _ _ _ => exact edge ab f hj n
  | join _ _ _ l r =>
    obtain ⟨_,e,g⟩ := l f.1
    obtain ⟨_,t,u⟩ := r f.2.1
    exact ⟨_,PiecewiseMesh.assemble e t,glue f.2.2 g u⟩

#print axioms merge
#print axioms glue
#print axioms edge
#print axioms compile

-- The whole tree's error is bounded by (b-a)/j with no dependence
-- on vertex count, tangent jumps, tag alignment or curvature.
theorem approximate (f : Receipt s i H P) (hk : 0<k) (n : Nat) :
    ∃ x, Late (PolygonChord.sums s i P) n x ∧ Near k x (gapV H z w) := by
  have h : 0<k*delta b a := mulPos hk ((gap _ _).mp (ordered P))
  let j := k*delta b a+1
  have big : k*delta b a<j := refl _
  have hj := tri h (weak big)
  have g := scale hj (show (1:Int)≤b.d*a.d from mulPos b.pos a.pos)
  rw [timesComm j 1,Int.one_mul] at g
  have m := tri big g
  obtain ⟨x,t,p,q⟩ := compile f hj n
  exact ⟨x,ChordReflection.includeLate t,GaugeLedger.small hk hj m p,GaugeLedger.small hk hj m q⟩

open NamedGraph (constant Agree)
open RationalAnchor (At)
theorem anchor {F : Family} {q : Value} (c : Cauchy F)
    (r : ∀ n k, 0<k → ∃ x, Late F n x ∧ Near k x q) : At F q := by
  have y : Supply F := fun n => let ⟨x,h,_⟩ := r n 1 (positive 0); ⟨x,h⟩
  have s : Supply (constant q) := fun n => ⟨q,n,Nat.le_refl _,rfl⟩
  have d : Cauchy (constant q) := by
    intro k hk
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,e⟩ ⟨_,_,f⟩ bad
    change x=q at e
    change y=q at f
    subst x;subst y
    exact noLt (refl _) (RelationalTail.pos hk bad)
  have u : JoinAudit.OftenClose F (constant q) := by
    intro n k hk
    obtain ⟨x,p,h⟩ := r n k hk
    exact ⟨x,q,p,⟨n,Nat.le_refl _,rfl⟩,h⟩
  have t : Agree F (constant q) :=
    (RelationalTail.same_iff y s c d).mpr ((JoinAudit.close_iff y s c d).mp u)
  have e : RationalAnchor.ExactOften (constant q) q := fun n => ⟨q,⟨n,Nat.le_refl _,rfl⟩,rfl⟩
  intro p
  have a := FixedSorted.both y s t p
  have b := RationalAnchor.strict e d p
  exact ⟨a.1.trans b.1,a.2.trans b.2⟩

-- Supply follows from the receipt; Cauchy may be proved independently.
theorem endpoint (f : Receipt s i H P) (c : Cauchy (PolygonChord.sums s i P)) :
    At (PolygonChord.sums s i P) (gapV H z w) :=
  anchor c (fun n _ h => approximate f h n)

theorem smooth (f : Receipt s i H P) (d : Smooth P) :
    At (PolygonChord.sums s i P) (gapV H z w) :=
  endpoint f (PolygonChord.polygon P d s i).1.2

#print axioms approximate
#print axioms anchor
#print axioms endpoint
#print axioms smooth
end PrimitiveChord
