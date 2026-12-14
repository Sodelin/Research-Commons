import SegmentFTC
import PiecewiseMesh
set_option autoImplicit false
namespace SegmentMesh
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector Plane Box)
open PlanarAlgebra (EqV mul)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open WindowSlope (area le)
open GaugeReplay (carryAdd carrySep)
open RelationalTail (Family Sep Late Supply Cauchy Lower Upper)
open MovingWindow (Near)
open RationalDensity (Graph Dense Uniform)
open SegmentFTC (Field along proj Hits diffV weight cell dense regular)
open StepMesh (Grid)
open MixedMesh (base stage)
variable {x y a b z w t : Value} {s k m : Int} {p v h u : Vector} {F : Field} {n : Nat}

def plus (z w : Vector) : Vector := (add z.1 w.1,add z.2 w.2)
def coord (i : Bool) (z : Vector) : Value := if i then z.1 else z.2
def graph (s : Int) (F : Field) (p v : Vector) (i : Bool) : Graph :=
  proj F p v (fun h => coord i (mul s h v))

-- One actual vector tag reading on each leaf, not independently
-- selected scalar integrals. The near-tag convention includes any
-- ordinary tag in the cell, and covers densely sampled zero widths.
inductive Read (s : Int) (F : Field) (p v : Vector) (a b : Value) :
    {x y : Value} → Grid k x y → Vector → Prop where
  | leaf {x y t : Value} {h : Vector} {xy : le x y} {e : ¬Sep k x y} :
      le a t → le t b → F (along p v t) h →
      (∀ r, le x r → le r y → Near k r t) →
      Read s F p v a b (Grid.leaf xy e) (mul s h (diffV (along p v y) (along p v x)))
  | join {x y z : Value} {g : Grid k x y} {t : Grid k y z} {l r : Vector} :
      Read s F p v a b g l → Read s F p v a b t r →
      Read s F p v a b (Grid.join g t) (plus l r)

variable {g : Grid k x y} {i : Bool}

theorem inside (hk : 0<k) (ax : le a x) (xt : le x t) (ty : le t y)
    (yb : le y b) (e : F (along p v t) h) {xy : le x y} {j : ¬Sep k x y} :
    Read s F p v a b (Grid.leaf xy j) (mul s h (diffV (along p v y) (along p v x))) := by
  have r := MixedMesh.inside (G:=fun z _ => z=t) (v:=t) hk ax xt ty yb rfl j
  obtain ⟨_,at',tb,rfl,w⟩ := r
  exact .leaf at' tb e w

private theorem joinCoord (z w : Vector) (i : Bool) :
    coord i (plus z w) = add (coord i z) (coord i w) := by cases i <;> rfl

private theorem leafCoord (s : Int) (p v h : Vector) (x y : Value) (i : Bool) :
    Same (coord i (mul s h (diffV (along p v y) (along p v x))))
      (area x y (coord i (mul s h v))) := by
  cases i
  · exact (cell s p v h x y).2
  exact (cell s p v h x y).1

theorem project (r : Read s F p v a b g u) (i : Bool) :
    ∃ z, MixedMesh.Read (graph s F p v i) a b g z ∧ Same (coord i u) z := by
  induction r with
  | @leaf x y t h _ _ at' tb e w =>
    exact ⟨_,.leaf ⟨_,at',tb,⟨h,e,rfl⟩,w⟩,leafCoord s p v h x y i⟩
  | join _ _ l r =>
    obtain ⟨_,f,e⟩ := l
    obtain ⟨_,t,w⟩ := r
    refine ⟨_,.join f t,?_⟩
    rw [joinCoord]
    exact carryAdd e w

-- Conversely one freely chosen projected scalar reading, on its
-- original grid, always lifts to an actual joint vector sum.
theorem lift (r : MixedMesh.Read (graph s F p v i) a b g z) :
    ∃ u, Read s F p v a b g u ∧ Same (coord i u) z := by
  induction r with
  | @leaf x y w _ _ q =>
    obtain ⟨t,at',tb,⟨h,e,rfl⟩,u⟩ := q
    exact ⟨_,.leaf at' tb e u,leafCoord s p v h x y i⟩
  | join _ _ l r =>
    obtain ⟨_,f,e⟩ := l
    obtain ⟨_,t,w⟩ := r
    refine ⟨_,.join f t,?_⟩
    rw [joinCoord]
    exact carryAdd e w

theorem every (s : Int) (d : Hits F p v a b) (hk : 0<k) (ax : le a x) (yb : le y b)
    (g : Grid k x y) : ∃ u, Read s F p v a b g u := by
  obtain ⟨_,t⟩ := MixedMesh.readable (dense d (fun h => coord true (mul s h v))) hk ax yb g
  obtain ⟨u,w,_⟩ := lift (i:=true) (s:=s) t
  exact ⟨u,w⟩

def sums (s : Int) (F : Field) (p v : Vector) (a b : Value) (i : Bool) : Family :=
  fun n z => ∃ g : Grid (stage n) a b, ∃ u, Read s F p v a b g u ∧ z=coord i u

theorem toBase (e : Late (sums s F p v a b i) n z) :
    ∃ w, Late (base (graph s F p v i) a b) n w ∧ Same z w := by
  obtain ⟨j,nj,g,u,r,rfl⟩ := e
  obtain ⟨w,h',f⟩ := project r i
  exact ⟨w,⟨j,nj,g,h'⟩,f⟩

theorem toSums (e : Late (base (graph s F p v i) a b) n z) :
    ∃ w, Late (sums s F p v a b i) n w ∧ Same z w := by
  obtain ⟨j,nj,g,r⟩ := e
  obtain ⟨u,q,t⟩ := lift r
  exact ⟨_,⟨j,nj,g,u,q,rfl⟩,t.symm⟩

#print axioms inside
#print axioms project
#print axioms lift
#print axioms every
#print axioms toBase
#print axioms toSums

theorem support : Supply (sums s F p v a b i) ↔ le a b ∧ Hits F p v a b := by
  constructor
  · intro h
    have q : Supply (base (graph s F p v i) a b) := by
      intro n
      obtain ⟨_,r⟩ := h n
      obtain ⟨_,w,_⟩ := toBase r
      exact ⟨_,w⟩
    obtain ⟨ab,d⟩ := MixedCriterion.support q
    refine ⟨ab,?_⟩
    intro t l r at' tb lt' tr
    obtain ⟨x,_,ax,xb,lx,xr,h,f,_⟩ := d t l r at' tb lt' tr
    exact ⟨x,h,ax,xb,lx,xr,f⟩
  rintro ⟨ab,d⟩ n
  obtain ⟨g⟩ := StepMesh.supply ab (stage n)
  obtain ⟨u,e⟩ := every s d (positive n) (refl _) (refl _) g
  exact ⟨_,n,Nat.le_refl _,g,u,e,rfl⟩

def Link (R S : Family) :=
  ∀ n z, Late R n z → ∃ w, Late S n w ∧ Same z w

private theorem transfer {R S : Family} (l : Link R S) (h : Cauchy S) : Cauchy R := by
  intro k hk
  obtain ⟨n,t⟩ := h k hk
  refine ⟨n,?_⟩
  intro x y hx hy bad
  obtain ⟨_,f,e⟩ := l _ _ hx
  obtain ⟨_,g,w⟩ := l _ _ hy
  exact t _ _ f g (carrySep w e bad)

theorem criterion : Cauchy (sums s F p v a b i) ↔ Cauchy (base (graph s F p v i) a b) :=
  ⟨transfer (fun _ _ => toSums),transfer (fun _ _ => toBase)⟩

private theorem accepts {R S : Family} (l : Link R S) (z : Value) :
    (Lower S z → Lower R z) ∧ (Upper S z → Upper R z) := by
  constructor
  · rintro ⟨k,hk,n,t⟩
    refine ⟨k,hk,n,?_⟩
    intro x hx
    obtain ⟨_,h,e⟩ := l _ _ hx
    exact carrySep (x:=z) (a:=z) rfl e.symm (t _ h)
  rintro ⟨k,hk,n,t⟩
  refine ⟨k,hk,n,?_⟩
  intro x hx
  obtain ⟨_,h,e⟩ := l _ _ hx
  exact carrySep e.symm (y:=z) (b:=z) rfl (t _ h)

theorem tests (s : Int) (F : Field) (p v : Vector) (a b : Value) (i : Bool) (z : Value) :
    (Lower (sums s F p v a b i) z ↔ Lower (base (graph s F p v i) a b) z) ∧
    (Upper (sums s F p v a b i) z ↔ Upper (base (graph s F p v i) a b) z) := by
  have f : Link (sums s F p v a b i) (base (graph s F p v i) a b) := fun _ _ => toBase
  have g : Link (base (graph s F p v i) a b) (sums s F p v a b i) := fun _ _ => toSums
  exact ⟨⟨(accepts g z).1,(accepts f z).1⟩,⟨(accepts g z).2,(accepts f z).2⟩⟩

theorem continuous (ab : le a b) (d : Hits F p v a b)
    (f : Uniform (proj F p v Prod.fst) a b) (g : Uniform (proj F p v Prod.snd) a b)
    (s : Int) (i : Bool) :
    Supply (sums s F p v a b i) ∧ Cauchy (sums s F p v a b i) ∧
    CutShape.IsCut (sums s F p v a b i) := by
  have h : Uniform (graph s F p v i) a b := by
    cases i
    · exact (regular s f g).2
    exact (regular s f g).1
  have r : Supply (sums s F p v a b i) := support.mpr ⟨ab,d⟩
  have t := criterion.mpr (MixedMesh.cauchy ab h)
  exact ⟨r,t,CleanCut.cut r t⟩

#print axioms support
#print axioms criterion
#print axioms tests
#print axioms continuous

-- One threshold works jointly for every independently tagged pair
-- of grids, at unrelated stocks and with unrelated subdivisions.
theorem convergence (ab : le a b) (f : Uniform (proj F p v Prod.fst) a b)
    (g : Uniform (proj F p v Prod.snd) a b) (s : Int) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ i j, m≤i → m≤j → ∀ (r : Grid i a b) (t : Grid j a b) u w,
      Read s F p v a b r u → Read s F p v a b t w → Box k u w := by
  obtain ⟨hr,hi⟩ := regular s f g
  obtain ⟨m,hm,r⟩ := MixedMesh.uniform ab hr hk
  obtain ⟨n,hn,t⟩ := MixedMesh.uniform ab hi hk
  have p' := orderJoin (refl m) (weak hn)
  rw [Int.add_zero] at p'
  have q' := orderJoin (refl n) (weak hm)
  rw [Int.add_zero,comm n] at q'
  refine ⟨_,tri hm p',?_⟩
  intro i j mi mj l z u w e h
  obtain ⟨x,rx,ex⟩ := project e true
  obtain ⟨y,ry,ey⟩ := project h true
  obtain ⟨o,io,eo⟩ := project e false
  obtain ⟨q,iq,eq⟩ := project h false
  have ix := tri p' mi
  have jy := tri p' mj
  have ix' := tri q' mi
  have jy' := tri q' mj
  exact ⟨⟨fun bad => r _ _ jy ix z l y x ry rx (carrySep ex ey bad),
      fun bad => r _ _ ix jy l z x y rx ry (carrySep ey ex bad)⟩,
    ⟨fun bad => t _ _ jy' ix' z l q o iq io (carrySep eo eq bad),
      fun bad => t _ _ ix' jy' l z o q io iq (carrySep eq eo bad)⟩⟩

#print axioms convergence
end SegmentMesh
