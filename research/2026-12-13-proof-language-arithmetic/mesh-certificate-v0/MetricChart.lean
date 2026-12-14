import CenteredGraph
set_option autoImplicit false
namespace MetricChart
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff Supply Cauchy Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open AdjacentSplice (Sat)
open MovingWindow (Near)
open NamedGraph (constant)
variable {X Y Z : Family} {a b p q l u x y : Value} {G : Value → Value → Prop} {k : Int}

-- Strict distance less than 1/k, certified for all sufficiently late
-- independent readings. No common clock or explicit selector.
def Close (k : Int) (X Y : Family) :=
  ∃ n, ∀ x y, Late X n x → Late Y n y → Near k x y

def Continuous (G : Value → Value → Prop) (a b : Value) (X Y : Family) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ x y, le a x → le x b → Sat G x y →
      Close m X (constant x) → Close k Y (constant y)

theorem core (s : Supply X) (c : Cauchy X) : Core (Lower X) (Upper X) := by
  have e := CleanCut.cut s c
  exact ⟨fun _ => RelationalTail.disjoint s,e.located,e.rounded_lower,e.rounded_upper⟩

private theorem mono {i j : Int} (p : 0<i) (h : i≤j) (e : Sep i x y) : Sep j x y :=
  tri e (rightScale ((gap _ _).mp (RelationalTail.pos p e)) h)

private theorem grow {i j : Int} (p : 0<i) : j≤j+i := by
  have g := orderJoin (refl j) (weak p)
  rw [Int.add_zero] at g
  exact g

theorem slack (s : Supply Y) (vl : Lower Y l) (wu : Upper Y u) :
    ∃ k : Int, 0<k ∧ ∀ Z, Close k Y Z → Lower Z l ∧ Upper Z u := by
  obtain ⟨i,ip,r,f⟩ := vl
  obtain ⟨j,jp,t,g⟩ := wu
  have d := mulPos (positive 1) ip
  have e := mulPos (positive 1) jp
  have left : 2*i≤2*i+2*j := grow e
  have right : 2*j≤2*i+2*j := by rw [comm];exact grow d
  refine ⟨_,tri d left,?_⟩
  rintro Z ⟨n,h⟩
  obtain ⟨y,v⟩ := s (r+t+n)
  have w := lower_cutoff (Nat.le_add_right _ _) v
  have p := f y (lower_cutoff (Nat.le_add_right _ _) w)
  have q := g y (lower_cutoff (Nat.le_add_left _ _) w)
  have near := fun z => h y z (lower_cutoff (Nat.le_add_left _ _) v)
  exact ⟨⟨_,d,n,fun z hz => (RelationalTail.split p z).resolve_right
    (fun b => (near z hz).2 (mono d left b))⟩,
    ⟨_,e,n,fun z hz => (RelationalTail.split q z).resolve_left
    (fun b => (near z hz).1 (mono e right b))⟩⟩

theorem width (hk : 0<k) (lp : Lower X p) (uq : Upper X q) (narrow : ¬Sep k p q)
    (yp : le p y) (yq : le y q) : Close k X (constant y) := by
  obtain ⟨i,h,r,f⟩ := lp
  obtain ⟨j,d,t,g⟩ := uq
  refine ⟨r+t,?_⟩
  rintro x z a' ⟨_,_,e⟩
  change z=y at e
  subst z
  have px : le p x := weak (RelationalTail.pos h (f x (lower_cutoff (Nat.le_add_right _ _) a')))
  have xq : le x q := weak (RelationalTail.pos d (g x (lower_cutoff (Nat.le_add_left _ _) a')))
  exact ⟨fun bad => narrow (CutMesh.left hk px (CutMesh.right hk yq bad)),
    fun bad => narrow (CutMesh.left hk yp (CutMesh.right hk xq bad))⟩

theorem chart (s : Supply X) (c : Cauchy X) (hk : 0<k) :
    ∃ p q, Lower X p ∧ Upper X q ∧ ∀ x, le p x → le x q → Close k X (constant x) := by
  obtain ⟨⟨l,v⟩,⟨u,w⟩⟩ := CleanCut.inhabited s c
  obtain ⟨p,q,e,f,g⟩ := CutMesh.narrow (core s c) v w hk
  exact ⟨p,q,e,f,fun _ => width hk e f g⟩

theorem inside (sx : Supply X) (lp : Lower X p) (uq : Upper X q) :
    ∃ k : Int, 0<k ∧ ∀ x, Close k X (constant x) → lt p x ∧ lt x q := by
  obtain ⟨k,h,t⟩ := slack sx lp uq
  refine ⟨k,h,?_⟩
  intro x e
  obtain ⟨⟨i,hi,n,f⟩,⟨j,hj,m,g⟩⟩ := t _ e
  exact ⟨RelationalTail.pos hi (f x ⟨n,Nat.le_refl _,rfl⟩),
    RelationalTail.pos hj (g x ⟨m,Nat.le_refl _,rfl⟩)⟩

theorem criterion (sx : Supply X) (cx : Cauchy X) (sy : Supply Y) (cy : Cauchy Y) :
    Continuous G a b X Y ↔
    CenteredGraph.Trap G a b (Lower X) (Upper X) (Lower Y) (Upper Y) := by
  constructor
  · intro h l u vl wu
    obtain ⟨k,hk,f⟩ := inside sy vl wu
    obtain ⟨m,hm,g⟩ := h k hk
    obtain ⟨p,q,lp,uq,w⟩ := chart sx cx hm
    refine ⟨p,q,lp,uq,?_⟩
    intro x y ax xb px xq e
    obtain ⟨a',b'⟩ := f y (g x y ax xb e (w _ (weak px) (weak xq)))
    exact ⟨weak a',weak b'⟩
  intro h k hk
  obtain ⟨l,u,vl,wu,w⟩ := chart sy cy hk
  obtain ⟨p,q,lp,uq,g⟩ := h l u vl wu
  obtain ⟨m,hm,f⟩ := inside sx lp uq
  refine ⟨m,hm,?_⟩
  intro x y ax xb e near
  obtain ⟨px,xq⟩ := f x near
  obtain ⟨ly,yu⟩ := g _ _ ax xb px xq e
  exact w _ ly yu

#print axioms core
#print axioms slack
#print axioms width
#print axioms chart
#print axioms inside
#print axioms criterion
end MetricChart
