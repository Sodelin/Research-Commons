import CircleTriangle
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
variable {k : Int} {x y z l u v w : Value} {i : Nat}

theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

theorem monotone {z : Value} (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

theorem both {z : Value} {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h




def vertex (i : Nat) (x : Value) : Vertex :=
  ⟨spin i (corner x),mag x,SimplePole.pos x⟩

theorem leaf_bottom (h : Band x y l u) (i : Nat) :
    Bottom (vertex i x) (vertex i y) l := by
  unfold Bottom
  dsimp only [vertex]
  rw [isometry]
  exact ⟨h.1,h.2.2.1⟩

theorem leaf_top (h : Band x y l u) (i : Nat) :
    Top (vertex i x) (vertex i y) u := by
  apply top_test.mpr
  dsimp only [vertex]
  rw [isometry]
  have d := rightScale u.pos h.1
  rw [zeroTimes] at d
  refine ⟨?_,h.2.2.2⟩
  apply unscale l.pos
  rw [Int.mul_zero,timesComm]
  exact tri d h.2.1

theorem bound {g : Grid k x y} (e : Length g l u) (i : Nat) :
    Top (vertex i x) (vertex i y) u := by
  induction e with
  | leaf h => exact leaf_top h i
  | join _ _ a b => exact triangle a b

-- No mesh bound, no need even for an upper bracket on any coarse chord.
inductive Inscribed (i : Nat) : Value → Value → Value → Prop where
  | leaf {x y l} : le x y → Bottom (vertex i x) (vertex i y) l → Inscribed i x y l
  | join {x y z l r} : Inscribed i x y l → Inscribed i y z r → Inscribed i x z (add l r)

theorem lower {g : Grid k x y} (e : Length g l u) (i : Nat) : Inscribed i x y l := by
  induction e with
  | leaf h => exact .leaf (by assumption) (leaf_bottom h i)
  | join _ _ a b => exact .join a b

theorem refine (e : Inscribed i x y l) (ax : le (atom 0) x) (k : Int) :
    ∃ g : Grid k x y, le l (hiSum g) := by
  have r {x y l : Value} (e : Inscribed i x y l) : le x y := by
    induction e with
    | leaf t _ => exact t
    | join _ _ u v => exact trans u v
  induction e with
  | leaf xy p =>
    obtain ⟨g⟩ := StepMesh.supply xy k
    exact ⟨g,dominate p (bound (lengths ax g) i)⟩
  | join a b h j =>
    obtain ⟨g,q⟩ := h ax
    obtain ⟨f,p⟩ := j (trans ax (r a))
    exact ⟨g.join f,both q p⟩

theorem upper_bound (e : Inscribed i (atom 0) (atom 1) l) : ¬Upper imag l := by
  intro h
  obtain ⟨k,p,n,t⟩ := (tests l).2.mpr h
  obtain ⟨g,a⟩ := refine e (refl _) (8*stage n)
  have d := lengths (refl _) g
  have r : Late readings n (hiSum g) := ⟨n,Nat.le_refl _,g,_,_,d,intersect d d,refl _,narrow8 (positive n) g⟩
  exact noLt a (RelationalTail.pos p (t _ r))

theorem supremum (i : Nat) (p : Value) :
    Lower imag p ↔ ∃ l, Inscribed i (atom 0) (atom 1) l ∧ lt p l := by
  constructor
  · intro e
    obtain ⟨k,h,n,t⟩ := (tests p).1.mpr e
    obtain ⟨g⟩ := StepMesh.supply (show le (atom 0) (atom 1) from weak (positive 0)) (8*stage n)
    have d := lengths (refl _) g
    have r : Late readings n (loSum g) := ⟨n,Nat.le_refl _,g,_,_,d,refl _,intersect d d,narrow8 (positive n) g⟩
    exact ⟨_,lower d i,RelationalTail.pos h (t _ r)⟩
  rintro ⟨l,e,q⟩
  obtain ⟨s,c⟩ := (PolygonChord.polygon _ SimplePole.ready (-1) false).1
  exact (RelationalTail.located s c q).resolve_right (upper_bound e)

#print axioms leaf_bottom
#print axioms leaf_top
#print axioms bound
#print axioms lower
#print axioms refine
#print axioms upper_bound
#print axioms supremum
end CircleChart
