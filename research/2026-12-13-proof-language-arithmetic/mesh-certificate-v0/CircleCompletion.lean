import CircleCredit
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


open CircleChart (score TurnBelow polygon_supremum)
open SimplePole (imag)
variable {r s : Int}

theorem trim (g : 0<k) (w : k≤n) (h : Snap n X x) : Snap k X x := by
  have m {a b : Value} (e : Sep k a b) : Sep n a b :=
    tri e (rightScale ((gap _ _).mp (RelationalTail.pos g e)) w)
  obtain ⟨l,u,⟨v,b,d⟩,t,c,p⟩ := h
  exact ⟨l,u,⟨v,b,mt m d⟩,t,c,mt m p⟩

inductive Path : Nat → Point → Nat → Point → Value → Prop where
  | single {i X j Y p} : Domain X → Domain Y → Before i X j Y →
      Credit i X j Y p → Path i X j Y p
  | join {i X j Y m Z p q} : Path i X j Y p → Path j Y m Z q → Path i X m Z (add p q)

theorem orderly (f : Path i X j Y p) : Domain X ∧ Domain Y ∧ Before i X j Y := by
  induction f with
  | single a b d _ => exact ⟨a,b,d⟩
  | join _ _ r s => exact ⟨r.1,s.2.1,chain r.2.2 s.2.2⟩

private theorem common (u : 0<r) (v : 0<s) : ∃ t : Int, 0<t ∧ r≤t ∧ s≤t := by
  by_cases h : r<s
  · exact ⟨s,v,weak h,refl _⟩
  exact ⟨r,u,refl _,order h⟩

theorem synchronize (f : Path i X j Y p) (hk : 0<k) :
    ∃ n : Int, 0<n ∧ ∀ x y, Snap n X x → Snap n Y y → (i=j → le x y) →
      ∃ l, Polygon i x j y l ∧ ¬Sep k l p := by
  induction f generalizing k with
  | single a b d g =>
    refine ⟨_,demand_pos hk,?_⟩
    intro x y h t r
    obtain ⟨_,l,s⟩ := edge g hk h t
    exact ⟨_,.edge (route (demand_pos hk) h t d.1 r) l,s⟩
  | join g h a b =>
    have e := mulPos (positive 1) hk
    obtain ⟨_,r,l⟩ := a e
    obtain ⟨_,s,u⟩ := b e
    obtain ⟨_,t,v,w⟩ := common r s
    refine ⟨_,t,?_⟩
    intro x z p q d
    obtain ⟨y,i,j,m⟩ := choose t (orderly h).1 (orderly g).2.2 (orderly h).2.2 p q d
    obtain ⟨_,a,c⟩ := l x y (trim r v p) (trim r v i) j
    obtain ⟨_,b,f⟩ := u y z (trim s w i) (trim s w q) m
    exact ⟨_,.join a b,joinNear c f⟩

def Turn (q : Value) := ∃ i X j Y u l, j≤3 ∧ Path i X j Y u ∧
  Credit j Y i X l ∧ le (score q) (add u l)

theorem sample (d : Domain X) (hk : 0<k) : ∃ x, Snap k X x := by
  have w : le (atom 0) (atom 1) := weak (positive 0)
  obtain ⟨x,a,b,v⟩ := clamp hk w (down d.1 (fix hk (refl _) w).2.2.2)
    (up d.2 (fix hk w (refl _)).2.2.1)
  exact ⟨x,a,b,v⟩

theorem ordered_pair (p : Domain X) (q : Domain Y) (f : Before i X j Y) (hk : 0<k) :
    ∃ x y, Snap k X x ∧ Snap k Y y ∧ (i=j → le x y) := by
  obtain ⟨x,h⟩ := sample p hk
  by_cases e : i=j
  · have w : le (atom 0) (atom 1) := weak (positive 0)
    obtain ⟨y,a,b,v⟩ := clamp hk h.2.1 (down (f.2 e) h.2.2.2)
      (up q.2 (fix hk w (refl _)).2.2.1)
    exact ⟨x,y,h,⟨trans h.1 a,b,v⟩,fun _ => a⟩
  obtain ⟨y,g⟩ := sample q hk
  exact ⟨x,y,h,g,fun t => False.elim (e t)⟩

theorem reduce (f : Turn q) (hk : 0<k) :
    ∃ i x j y u l, Route 0 (atom 0) i x ∧ Polygon i x j y u ∧
      Route j y 3 (atom 1) ∧ Bottom (vertex j y) (vertex i x) l ∧ ¬Sep k (add u l) (score q) := by
  obtain ⟨i,X,j,Y,u,l,d,p,e,g⟩ := f
  have b := mulPos (positive 1) hk
  obtain ⟨_,h,s⟩ := synchronize p b
  obtain ⟨_,t,v,w⟩ := common h (demand_pos b)
  obtain ⟨a,c,m⟩ := orderly p
  obtain ⟨x,y,r,o,n⟩ := ordered_pair a c m t
  obtain ⟨_,z,f⟩ := s x y (trim h v r) (trim h v o) n
  obtain ⟨_,y',f'⟩ := edge e b (trim (demand_pos b) w o) (trim (demand_pos b) w r)
  have q' : le (atom 0) (atom 1) := weak (positive 0)
  exact ⟨i,x,j,y,_,_,route t (fix t (refl _) q') r (Nat.zero_le i) (fun _ => r.1),
    z,route t o (fix t q' (refl _)) d (fun _ => o.2.1),y',
    fun h' => joinNear f f' (CutMesh.right hk g h')⟩

#print axioms orderly
#print axioms synchronize
#print axioms ordered_pair
#print axioms reduce

open CircleChart (sym mix)
private theorem inc (x : Value) (h : lt y z) : lt (add x y) (add x z) := by
  dsimp only [lt,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  have e := ltScale (mulPos x.pos x.pos) h
  rw [timesComm,timesComm (x.d*x.d)] at e
  have a {m n : Int} (e : m<n) (t : Int) : t+m<t+n := by
    apply (gap _ _).mpr
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
    exact (gap _ _).mp e
  exact a e _



theorem below (f : Turn q) (pq : lt p q) : TurnBelow p := by
  have combine {x y a b : Value} (h : lt x y) (g : lt a b) : lt (add x a) (add y b) := by
    have t := inc x g
    rw [sym y b]
    rw [sym x b] at t
    exact (CutHost.embed.mp (CutHost.trans (CutHost.embed.mpr t) (CutHost.embed.mpr (inc b h))))
  have e : lt (score p) (score q) := combine (combine (combine pq pq) pq) pq
  have h := mulPos (score p).pos (score q).pos
  have t := scale h (show 1≤(score q).v*(score p).d-(score p).v*(score q).d from (gap _ _).mp e)
  rw [timesComm _ 1,Int.one_mul] at t
  obtain ⟨i,x,j,y,u,l,r,m,s,g,b⟩ := reduce f h
  exact ⟨i,x,j,y,u,l,r,m,s,g,order (fun z => b (CutMesh.left h (weak z) t))⟩

def Valid (x : Value) := le (atom 0) x ∧ le x (atom 1)

theorem present (e : Route i x j y) :
    Valid x ∧ Valid y ∧ Before i (rat x) j (rat y) := by
  induction e with
  | part a b c =>
    exact ⟨⟨a,trans b c⟩,⟨trans a b,c⟩,Nat.le_refl _,fun _ => weaken b⟩
  | axis i =>
    have p : le (atom 0) (atom 1) := weak (positive 0)
    exact ⟨⟨p,refl _⟩,⟨refl _,p⟩,Nat.le_succ i,
      fun q => False.elim (Nat.ne_of_lt (Nat.lt_succ_self i) q)⟩
  | join _ _ a b => exact ⟨a.1,b.2.1,chain a.2.2 b.2.2⟩

theorem credit (a : Valid x) (b : Valid y) (t : Bottom (vertex i x) (vertex j y) p) :
    Credit i (rat x) j (rat y) p := fun _ h => ⟨_,_,fix h a.1 a.2,fix h b.1 b.2,t⟩

theorem embed (h : Polygon i x j y p) : Path i (rat x) j (rat y) p := by
  induction h with
  | edge r t =>
    obtain ⟨a,b,f⟩ := present r
    exact .single ⟨weaken a.1,weaken a.2⟩ ⟨weaken b.1,weaken b.2⟩ f (credit a b t)
  | join _ _ a b => exact .join a b

theorem lift (h : TurnBelow q) : Turn q := by
  obtain ⟨i,x,j,y,u,l,r,m,s,g,b⟩ := h
  exact ⟨i,rat x,j,rat y,u,l,(present s).2.2.1,embed m,credit (present s).1 (present r).2.1 g,b⟩

theorem supremum (p : Value) : Lower imag p ↔ ∃ q, Turn q ∧ lt p q := by
  constructor
  · intro h
    obtain ⟨q,t,g⟩ := (polygon_supremum p).mp h
    exact ⟨q,lift t,g⟩
  rintro ⟨q,t,g⟩
  obtain ⟨r,v,w⟩ := (rat q).core.left p g
  exact (polygon_supremum p).mpr ⟨r,below t w,v⟩

theorem upper (p : Value) : Upper imag p ↔ ∃ u, lt u p ∧ ∀ q, Turn q → le q u := by
  constructor
  · intro h
    obtain ⟨u,g,f⟩ := (CircleChart.polygon_upper p).mp h
    refine ⟨u,g,?_⟩
    intro q v
    apply order
    intro y
    obtain ⟨r,l,m⟩ := (rat q).core.left u y
    exact noLt (f _ (below v m)) l
  rintro ⟨u,g,f⟩
  exact (CircleChart.polygon_upper p).mpr ⟨u,g,fun _ h => f _ (lift h)⟩

#print axioms below
#print axioms present
#print axioms embed
#print axioms lift
#print axioms supremum
#print axioms upper
end CircleCompletion
