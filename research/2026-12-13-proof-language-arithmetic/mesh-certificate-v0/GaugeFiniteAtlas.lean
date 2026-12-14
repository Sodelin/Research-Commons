import GaugeAtlas
set_option autoImplicit false
namespace GaugeFiniteAtlas
open ModulusZone (Value)
open SignedOrderCore PairArithmetic GaugeConnectivity
open WindowSlope (le)
open AdjacentSplice (Same Sat)
variable {a b l h x : Value} {R : Value → Nat → Prop} {n : Nat}

def Inside (l h x : Value) :=
  l.v*x.d < x.v*l.d ∧ x.v*h.d < h.v*x.d

-- A finite stock of possible rational boundaries.  Neither a common
-- denominator nor a choice of one chart, center or radius per point.
def Intervals (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∃ N : Nat, ∃ L H : Nat → Value, ∀ x, le a x → le x b →
    ∃ i, i<N ∧ Inside (L i) (H i) x ∧ ∃ t m, le a t ∧ le t b ∧ R t m ∧
      ∀ y, Inside (L i) (H i) y → Ball n m t y

theorem transport {D U V : Int} {d : 0<D}
    (e : Same ⟨U,D,d⟩ l) (f : Same ⟨V,D,d⟩ h) :
    GaugeAtlas.Inside D U V x ↔ Inside l h x := by
  change U*l.d=l.v*D at e
  change V*h.d=h.v*D at f
  have low : U*x.d<x.v*D ↔ l.v*x.d<x.v*l.d := by
    have g : l.d*(U*x.d) = D*(l.v*x.d) := by
      rw [←slide,timesComm l.d,e,timesComm l.v,slide]
    have j : l.d*(x.v*D)=D*(x.v*l.d) := by
      rw [switch l.d,timesComm l.d D,switch x.v]
    constructor
    · intro w
      have p := ltScale l.pos w
      rw [g,j] at p
      exact ltUnscale d p
    · intro w
      have p := ltScale d w
      rw [←g,←j] at p
      exact ltUnscale l.pos p
  have high : x.v*D<V*x.d ↔ x.v*h.d<h.v*x.d := by
    have g : h.d*(V*x.d) = D*(h.v*x.d) := by
      rw [←slide,timesComm h.d,f,timesComm h.v,slide]
    have j : h.d*(x.v*D)=D*(x.v*h.d) := by
      rw [switch h.d,timesComm h.d D,switch x.v]
    constructor
    · intro w
      have p := ltScale h.pos w
      rw [g,j] at p
      exact ltUnscale d p
    · intro w
      have p := ltScale d w
      rw [←g,←j] at p
      exact ltUnscale h.pos p
  exact ⟨fun w => ⟨low.mp w.1,high.mp w.2⟩,fun w => ⟨low.mpr w.1,high.mpr w.2⟩⟩

theorem align (N : Nat) (L H : Nat → Value) :
    ∃ D : Int, ∃ d : 0<D, ∀ i, i<N → ∃ u v : Int,
      Same ⟨u,D,d⟩ (L i) ∧ Same ⟨v,D,d⟩ (H i) := by
  let B := fun i => (L i).d*(H i).d
  let D := TableSupply.product B N
  have d : 0<D := TableSupply.product_pos B N (fun i => mulPos (L i).pos (H i).pos)
  refine ⟨D,d,?_⟩
  intro i hi
  let c := TableSupply.complement B i N
  have e : (L i).d*(H i).d*c=D := TableSupply.factor B _ _ hi
  refine ⟨(L i).v*((H i).d*c),(H i).v*((L i).d*c),?_,?_⟩
  · change (L i).v*((H i).d*c)*(L i).d=(L i).v*D
    rw [slide,timesComm _ (L i).d,←slide (L i).d,e]
  · change (H i).v*((L i).d*c)*(H i).d=(H i).v*D
    rw [slide,timesComm _ (H i).d,←slide (H i).d,timesComm (H i).d,e]

theorem compile (ab : le a b) (c : Intervals a b R n) : GaugeAtlas.Atlas a b R n := by
  obtain ⟨N,L,H,q⟩ := c
  let F := fun i => if i=N then a else L i
  let K := fun i => if i=N then b else H i
  obtain ⟨D,d,entries⟩ := align (N+1) F K
  obtain ⟨U,V,e,f⟩ := entries N (Nat.lt_succ_self _)
  dsimp only [F,K] at e f
  rw [if_pos rfl] at e f
  have uv : U≤V := by
    have w := scale d ab
    have x : D*(a.v*b.d)=a.d*(b.d*U) := by
      change U*a.d=a.v*D at e
      rw [←slide,timesComm D,←e,timesComm U,slide,timesComm U]
    have y : D*(b.v*a.d)=a.d*(b.d*V) := by
      change V*b.d=b.v*D at f
      rw [←slide,timesComm D,←f,timesComm _ a.d,timesComm V]
    rw [x,y] at w
    exact unscale b.pos (unscale a.pos w)
  refine ⟨D,U,V,d,uv,e,f,?_⟩
  intro x ax xb
  obtain ⟨i,hi,p,t,m,l,h,g,s⟩ := q _ ax xb
  obtain ⟨u,v,r,z⟩ := entries i (Nat.lt_succ_of_lt hi)
  dsimp only [F,K] at r z
  rw [if_neg (Nat.ne_of_lt hi)] at r z
  exact ⟨u,v,t,m,(transport r z).mpr p,l,h,g,fun y j => s y ((transport r z).mp j)⟩

theorem cover {G : Value → Value → Prop} (ab : le a b) (c : ∀ n, Intervals a b R n)
    (rb : ∃ m, R b m)
    (stable : ∀ x y m, R x m → Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeAtlas.cover ab (fun n => compile ab (c n)) rb stable s

#print axioms transport
#print axioms align
#print axioms compile
#print axioms cover
end GaugeFiniteAtlas
