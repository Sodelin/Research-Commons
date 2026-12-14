import CircleSup
import RealGrid
set_option autoImplicit false
namespace CircleCompletion
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Upper Lower)
open CutHost (Point rat)
open WindowSlope (le)
open MovingWindow (atom)
open EndpointMotion (add)
open CircleChart (vertex Top Bottom Route Polygon trans)
open CutAudit (lt)
variable {X Y Z : Point} {i j m : Nat} {a b c x y z l u p q : Value} {k n : Int}

def Weak (X Y : Point) := (∀ p, X.L p → Y.L p) ∧ (∀ p, Y.U p → X.U p)
def Domain (X : Point) := Weak (rat (atom 0)) X ∧ Weak X (rat (atom 1))
def Before (i : Nat) (X : Point) (j : Nat) (Y : Point) := i≤j ∧ (i=j → Weak X Y)
def Up (k : Int) (X : Point) (x : Value) := ∃ u, X.U u ∧ ¬Sep k x u
def Down (k : Int) (X : Point) (x : Value) := ∃ l, X.L l ∧ ¬Sep k l x
def Snap (k : Int) (X : Point) (x : Value) :=
  le (atom 0) x ∧ le x (atom 1) ∧ Up k X x ∧ Down k X x

theorem weaken (xy : le x y) : Weak (rat x) (rat y) := by
  constructor
  · intro p h
    have f := scale p.pos xy
    have g := ltScale y.pos (show p.v*x.d<x.v*p.d from h)
    change p.v*y.d<y.v*p.d
    apply ltUnscale x.pos
    simp only [slide,switch,timesComm] at f g ⊢
    exact tri g f
  intro p h
  have f := scale p.pos xy
  have g := ltScale x.pos (show y.v*p.d<p.v*y.d from h)
  change x.v*p.d<p.v*x.d
  apply ltUnscale y.pos
  change y.d*(x.v*p.d)<y.d*(p.v*x.d)
  simp only [slide,switch,timesComm] at f g ⊢
  exact weakStrict f g

theorem chain (e : Before i X j Y) (f : Before j Y m Z) : Before i X m Z := by
  refine ⟨Nat.le_trans e.1 f.1,?_⟩
  rintro rfl
  have h := Nat.le_antisymm e.1 f.1
  exact ⟨fun p l => (f.2 h.symm).1 p ((e.2 h).1 p l),
    fun p u => (e.2 h).2 p ((f.2 h.symm).2 p u)⟩

theorem fix (hk : 0<k) (l : le (atom 0) x) (u : le x (atom 1)) : Snap k (rat x) x := by
  obtain ⟨a,b,t,v,h,f,g⟩ := ClosureTag.estimate_rat x hk
  exact ⟨l,u,⟨b,v,fun s => h (CutMesh.left hk f s)⟩,
    a,t,fun s => h (CutMesh.right hk g s)⟩

theorem clamp (hk : 0<k) (lr : le l u) (low : Down k X l) (high : Up k X u) :
    ∃ x, le l x ∧ le x u ∧ Up k X x ∧ Down k X x := by
  obtain ⟨v,a,b,r,s,h,t,g⟩ := ClosureTag.exists_estimate X hk
  have w : Up k X v := ⟨b,s,fun e => h (CutMesh.left hk t e)⟩
  have f : Down k X v := ⟨a,r,fun e => h (CutMesh.right hk g e)⟩
  by_cases q : v.v*l.d<l.v*v.d
  · exact ⟨l,refl _,lr,⟨b,s,fun e => h (CutMesh.left hk (trans t (weak q)) e)⟩,low⟩
  by_cases p : u.v*v.d<v.v*u.d
  · exact ⟨u,lr,refl _,high,a,r,fun e => h (CutMesh.right hk (trans (weak p) g) e)⟩
  exact ⟨v,order q,order p,w,f⟩

theorem up (a : Weak Y X) (e : Up k X x) : Up k Y x := by
  obtain ⟨q,h,f⟩ := e
  exact ⟨q,a.2 q h,f⟩

theorem down (a : Weak X Y) (e : Down k X x) : Down k Y x := by
  obtain ⟨q,h,f⟩ := e
  exact ⟨q,a.1 q h,f⟩

theorem choose (hk : 0<k) (d : Domain Y) (e : Before i X j Y) (f : Before j Y m Z)
    (h : Snap k X x) (t : Snap k Z z) (r : i=m → le x z) :
    ∃ y, Snap k Y y ∧ (i=j → le x y) ∧ (j=m → le y z) := by
  have w : le (atom 0) (atom 1) := weak (positive 0)
  have a := down d.1 (fix hk (refl _) w).2.2.2
  have b := up d.2 (fix hk w (refl _)).2.2.1
  by_cases l : i=j
  · have lo := down (e.2 l) h.2.2.2
    by_cases u : j=m
    · obtain ⟨y,g,p,v⟩ := clamp hk (r (l.trans u)) lo (up (f.2 u) t.2.2.1)
      exact ⟨y,⟨trans h.1 g,trans p t.2.1,v⟩,fun _ => g,fun _ => p⟩
    obtain ⟨y,g,p,v⟩ := clamp hk h.2.1 lo b
    exact ⟨y,⟨trans h.1 g,p,v⟩,fun _ => g,fun q => False.elim (u q)⟩
  by_cases u : j=m
  · obtain ⟨y,g,p,v⟩ := clamp hk t.1 a (up (f.2 u) t.2.2.1)
    exact ⟨y,⟨g,trans p t.2.1,v⟩,fun q => False.elim (l q),fun _ => p⟩
  obtain ⟨y,g,p,v⟩ := clamp hk w a b
  exact ⟨y,⟨g,p,v⟩,fun q => False.elim (l q),fun q => False.elim (u q)⟩

theorem route (hk : 0<k) (h : Snap k X x) (t : Snap k Y y) (e : i≤j) (f : i=j → le x y) :
    Route i x j y := by
  induction e generalizing y Y with
  | refl => exact .part h.1 (f rfl) t.2.1
  | @step j ij ih =>
    have w : le (atom 0) (atom 1) := weak (positive 0)
    have g : Route i x j (atom 1) := by
      have s : Snap k (rat (atom 1)) (atom 1) := fix hk w (refl _)
      exact ih s (fun _ => h.2.1)
    exact .join (.join g (.axis _)) (.part (refl _) t.1 t.2.1)


theorem nearer (hk : 0<k) (a : Snap (2*k) X x) (b : Snap (2*k) X y) :
    ¬Sep k x y := by
  obtain ⟨u,s,d⟩ := a.2.2.1
  obtain ⟨l,r,f⟩ := b.2.2.2
  exact fun h => f (CutMesh.left (mulPos (positive 1) hk) (weak (CutAudit.separated X.core r s))
    ((RelationalTail.split h u).resolve_left d))

#print axioms nearer
#print axioms weaken
#print axioms chain
#print axioms fix
#print axioms clamp
#print axioms choose
#print axioms route
end CircleCompletion
