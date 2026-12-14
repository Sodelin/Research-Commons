import GaugeConnectivity
import CutAudit
set_option autoImplicit false
namespace GaugeSupremum
open ModulusZone (Value)
open RelationalTail (Sep halve mid)
open SignedOrderCore PairArithmetic GaugeConnectivity
open WindowSlope (le)
open CutAudit (lt Core)
variable {a b x y z : Value} {R : Value → Nat → Prop} {n : Nat}

-- Every completed point in the closed interval has an open rational
-- chart; no global finiteness, denominator bound or center selector.
def Charts (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∀ L U : Value → Prop, Core L U →
    (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ l h t m, L l ∧ U h ∧ le a t ∧ le t b ∧ R t m ∧
      ∀ x, le a x → le x b → lt l x → lt x h → Ball n m t x

inductive Path (a b : Value) (R : Value → Nat → Prop) (n : Nat) : Value → Prop where
  | start : Path a b R n a
  | step {x y} : Path a b R n x → le a y → le y b →
      Patch a b R n x y → Path a b R n y

def L (a b : Value) (R : Value → Nat → Prop) (n : Nat) (x : Value) :=
  ∃ y, Path a b R n y ∧ lt x y

def U (a b : Value) (R : Value → Nat → Prop) (n : Nat) (y : Value) :=
  ∃ x, lt x y ∧ ¬L a b R n x

-- Locatedness is stated separately, not silently inferred from
-- inhabitation and boundedness. Only a single reachability cut per n.
def Locate (a b : Value) (R : Value → Nat → Prop) (n : Nat) :=
  ∀ x y, lt x y → L a b R n x ∨ ¬L a b R n y

private theorem mid_between (h : lt x y) : lt x (mid x y) ∧ lt (mid x y) y := by
  have d : 1≤y.v*x.d-x.v*y.d := (gap _ _).mp h
  have c : Sep (x.d*y.d) x y := by
    have j := scale (mulPos x.pos y.pos) d
    rw [timesComm _ 1,Int.one_mul] at j
    exact j
  have s := halve c
  have k := mulPos (positive 1) (mulPos x.pos y.pos)
  exact ⟨RelationalTail.pos k s.1,RelationalTail.pos k s.2⟩

private theorem tr (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

private theorem endpoints (ab : le a b) (p : Path a b R n x) : le a x ∧ le x b := by
  cases p with
  | start => exact ⟨refl _,ab⟩
  | step _ l r _ => exact ⟨l,r⟩

theorem core (g : Locate a b R n) : Core (L a b R n) (U a b R n) := by
  constructor
  · rintro x ⟨y,p,t⟩ ⟨w,h,e⟩
    exact e ⟨y,p,tr (weak h) t⟩
  · intro x y h
    obtain ⟨i,j⟩ := mid_between h
    exact (g _ _ i).imp_right (fun e => ⟨_,j,e⟩)
  · rintro x ⟨y,p,t⟩
    obtain ⟨i,j⟩ := mid_between t
    exact ⟨_,i,y,p,j⟩
  · rintro y ⟨x,t,e⟩
    obtain ⟨i,j⟩ := mid_between t
    exact ⟨_,j,x,i,e⟩

theorem path (ab : le a b) (c : Charts a b R n) (g : Locate a b R n) :
    Path a b R n b := by
  have lo : ∀ x, lt x a → L a b R n x := fun _ h => ⟨a,.start,h⟩
  have hi : ∀ y, lt b y → U a b R n y := by
    intro y h
    refine ⟨b,h,?_⟩
    rintro ⟨x,p,t⟩
    exact noLt (endpoints ab p).2 t
  obtain ⟨l,h,t,m,⟨x,p,lx⟩,⟨u,uh,neg⟩,at',tb,r,ok⟩ := c _ _ (core g) lo hi
  have xu : le x u := order (fun e => neg ⟨x,p,e⟩)
  obtain ⟨ax,xb⟩ := endpoints ab p
  have visit (y : Value) (ay : le a y) (yb : le y b) (ly : lt l y) (yh : lt y h) :
      Path a b R n y :=
    .step p ay yb ⟨t,m,at',tb,r,ok _ ax xb lx (tr xu uh),ok _ ay yb ly yh⟩
  by_cases bh : b.v*h.d<h.v*b.d
  · exact visit b ab (refl _) (tt lx xb) bh
  obtain ⟨uw,wh⟩ := mid_between uh
  have xw := tr xu uw
  exact False.elim (neg ⟨_,visit _ (weak (tr ax xw)) (weak (tt wh (order bh)))
    (tt lx (weak xw)) wh,uw⟩)

theorem connected (ab : le a b) (c : Charts a b R n) (g : Locate a b R n) :
    Connected a b R n := by
  intro C ca step
  have e : ∀ x, Path a b R n x → C x := by
    intro x hx
    induction hx with
    | start => exact ca
    | step _ _ yb q ih => exact step _ _ yb q ih
  exact e b (path ab c g)

theorem cover {G : Value → Value → Prop} (ab : le a b)
    (c : ∀ n, Charts a b R n) (g : ∀ n, Locate a b R n)
    (rb : ∃ m, R b m)
    (stable : ∀ x y m, R x m → AdjacentSplice.Same x y → R y m)
    (s : ∀ x m, R x m → ∃ y, AdjacentSplice.Sat G x y) :
    GaugeWindow.Cover G a b R :=
  GaugeConnectivity.cover ab (fun n => connected ab (c n) (g n)) rb stable s

theorem from_em (em : ∀ p : Prop, p ∨ ¬p) : Locate a b R n := by
  intro x y h
  exact (em (L a b R n y)).imp_left (fun ⟨z,p,t⟩ => ⟨z,p,tr (weak h) t⟩)

-- Honest strength check: under full chart coverage, locating that
-- supremum is equivalent to actual finite path existence.
theorem cost (ab : le a b) (c : Charts a b R n) :
    Locate a b R n ↔ Path a b R n b := by
  refine ⟨path ab c,?_⟩
  intro p x y h
  by_cases xb : x.v*b.d<b.v*x.d
  · exact .inl ⟨_,p,xb⟩
  right
  rintro ⟨z,q,t⟩
  exact noLt (order xb) (tt h (weak (tt t (endpoints ab q).2)))

#print axioms cost
#print axioms core
#print axioms path
#print axioms connected
#print axioms cover
#print axioms from_em
end GaugeSupremum
