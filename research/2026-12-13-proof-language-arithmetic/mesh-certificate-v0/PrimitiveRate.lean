import PositiveOrdinary
import NamedRate
set_option autoImplicit false
namespace PrimitiveRate
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open WindowSlope (area le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open ReverseLocal (atPoint)
variable {X Y F G : Family} {l u x y z a b : Value}

def formed (X F Y G : Family) : Family := fun n z =>
  ∃ x f y g, Late X n x ∧ Late F n f ∧ Late Y n y ∧ Late G n g ∧
    lt x y ∧ Same (area x y z) (add g (neg f))

theorem late {n : Nat} : Late (formed X F Y G) n z ↔ formed X F Y G n z := by
  constructor
  · rintro ⟨j,h,x,f,y,g,r,s,t,v,o,e⟩
    exact ⟨x,f,y,g,lower_cutoff h r,lower_cutoff h s,lower_cutoff h t,lower_cutoff h v,o,e⟩
  exact fun e => ⟨n,Nat.le_refl n,e⟩

theorem supply (sx : Supply X) (sf : Supply F) (sy : Supply Y) (sg : Supply G)
    (h : Up X Y) : Supply (formed X F Y G) := by
  obtain ⟨k,hk,m,t⟩ := h
  intro n
  obtain ⟨x,rx⟩ := sx (n+m)
  obtain ⟨y,ry⟩ := sy (n+m)
  obtain ⟨f,rf⟩ := sf n
  obtain ⟨g,rg⟩ := sg n
  have xy := RelationalTail.pos hk
    (t x y (lower_cutoff (Nat.le_add_left _ _) rx) (lower_cutoff (Nat.le_add_left _ _) ry))
  have p : 0<delta y x := (gap _ _).mp xy
  let w := add g (neg f)
  refine ⟨⟨w.v*(y.d*x.d),w.d*delta y x,mulPos w.pos p⟩,late.mpr
    ⟨x,f,y,g,lower_cutoff (Nat.le_add_right _ _) rx,rf,lower_cutoff (Nat.le_add_right _ _) ry,rg,
      xy,?_⟩⟩
  dsimp only [Same,area]
  apply anti <;> simp only [w,slide,timesComm,switch] <;> exact refl _

theorem hits (s : Supply (formed X F Y G)) (p : Lower (formed X F Y G) l)
    (q : Upper (formed X F Y G) u) : PositiveComparison.Hits X F Y G l u := by
  obtain ⟨k,hk,i,r⟩ := p
  obtain ⟨j,hj,m,t⟩ := q
  intro n
  obtain ⟨z,hz⟩ := s (n+(i+m))
  have f := lower_cutoff (Nat.le_add_left _ _) hz
  have lo := RelationalTail.pos hk (r _ (lower_cutoff (Nat.le_add_right _ _) f))
  have hi := RelationalTail.pos hj (t _ (lower_cutoff (Nat.le_add_left _ _) f))
  obtain ⟨x,v,y,g,rx,rv,ry,rg,xy,e⟩ := late.mp (lower_cutoff (Nat.le_add_right _ _) hz)
  exact ⟨x,v,y,g,z,rx,rv,ry,rg,xy,e,weak lo,weak hi⟩

def Probe (P : Value → Family) (a b : Value) (X M : Family)
    (L U : Value → Prop) (V W : Value → Prop) :=
  ∀ l u, V l → W u → ∃ p q, L p ∧ U q ∧
    (∀ x, le a x → lt p x → L x →
      Lower (formed (constant x) (atPoint P x) X M) l ∧
      Upper (formed (constant x) (atPoint P x) X M) u) ∧
    (∀ y, le y b → lt y q → U y →
      Lower (formed X M (constant y) (atPoint P y)) l ∧
      Upper (formed X M (constant y) (atPoint P y)) u)

#print axioms late
#print axioms supply
#print axioms hits

def Derivative (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M V W, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Core V W ∧ (∃ v, V v) ∧ (∃ w, W w) ∧
      CenteredGraph.Trap G a b L U V W ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      Probe P a b X M L U V W

private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

theorem left (h : Lower X x) : Up (constant x) X := by
  obtain ⟨k,hk,n,t⟩ := h
  refine ⟨k,hk,n,?_⟩
  rintro z y ⟨_,_,f⟩ g
  change z=x at f
  rw [f]
  exact t y g

theorem right (h : Upper X x) : Up X (constant x) := by
  obtain ⟨k,hk,n,t⟩ := h
  refine ⟨k,hk,n,?_⟩
  rintro y z g ⟨_,_,f⟩
  change z=x at f
  rw [f]
  exact t y g

variable {P : Value → Family} {H : Value → Value → Prop}

theorem derivative (h : Derivative P H a b) (s : EndpointTest.Supplied P a b) :
    PositiveAnchor.Derivative P H a b := by
  intro L U c lo hi
  obtain ⟨X,M,V,W,sx,cx,e,sm,cm,d,v,w,t,j,test⟩ := h L U c lo hi
  refine ⟨X,M,V,W,sx,cx,e,sm,cm,d,v,w,t,j,?_⟩
  intro l u vl wu
  obtain ⟨p,q,lp,uq,A,B⟩ := test l u vl wu
  refine ⟨p,q,lp,uq,?_,?_⟩
  · intro x ax px lx
    have xb : le x b := order (fun bad => c.apart x lx (hi x bad))
    obtain ⟨r,f⟩ := A x ax px lx
    exact hits (supply (fixed x) (s x ax xb) sx sm (left ((e x).1.mpr lx))) r f
  intro y yb yq uy
  have ay : le a y := order (fun bad => c.apart y (lo y bad) uy)
  obtain ⟨r,f⟩ := B y yb yq uy
  exact hits (supply sx sm (fixed y) (s y ay yb) (right ((e y).2.mpr uy))) r f

theorem ordinary (ab : lt a b) (dense : DenseGauge.Dense H a b)
    (h : Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (bars : ∀ x y, le a x → le y b → lt x y → GaugeBar.Bar x y) :
    GaugeOrdinary.Conclusion P H a b :=
  PositiveOrdinary.ordinary ab dense (derivative h s) s bars
#print axioms left
#print axioms right
#print axioms derivative
#print axioms ordinary
end PrimitiveRate
