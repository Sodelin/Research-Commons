import EndpointTest
set_option autoImplicit false
namespace GaugeWindow
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open CoordinateStocks ArbitraryTag
open AdjacentSplice (Same Sat)
open ReverseWindow (Cell Ledger precision)
open ReverseLocal (atPoint chain)
open EndpointTest (Step)
open MovingWindow (Near)
open NamedGraph (Agree)

variable {G : Value → Value → Prop} {a b x y : Value} {p : Native}
variable {P : Value → Family} {j k : Int} {n : Nat}

def increment (P : Value → Family) (a b : Value) :=
  PrimitiveIncrement.difference (atPoint P b) (atPoint P a)

def node (P : Value → Family) (p : Native) (t : Int) :=
  atPoint P ⟨t,p.stock,p.stockPos⟩

def Safe (P : Value → Family) (p : Native) (A : Table (Sat G) p) (j : Int) :=
  ∀ i, i<p.last → Step (node P p (p.node i)) (node P p (p.node (i+1)))
    p.stock A.S j (p.node (i+1)-p.node i) (A.val i)

-- No fixed mesh forces safety. This retains all certified grids,
-- including those adapted to different tag-dependent neighborhoods.
def gauge (P : Value → Family) (G : Value → Value → Prop) (a b : Value) : Family :=
  fun n z => ∃ p : Native, Same (left p) a ∧ Same (right p) b ∧
    ∃ A : Table (Sat G) p, Safe P p A (precision (Int.ofNat n+1) a b) ∧
      (Int.ofNat n+1)*A.h<p.stock ∧ AdjacentSplice.read A=z

theorem inclusion (u : Late (gauge P G a b) n x) : Late (window G a b) n x := by
  obtain ⟨i,h,p,l,r,A,_,g,e⟩ := u
  exact ⟨i,h,p,l,r,A,g,e⟩

private theorem move {n : Nat} (h : Same a b) (s : Late (atPoint P a) n x) :
    Late (atPoint P b) n x := by
  obtain ⟨i,t,z,e,q⟩ := s
  exact ⟨i,t,z,AdjacentSplice.same_trans e h,q⟩


private theorem ends {Q : Int} (q : 0<Q) {u w : Int}
    (l : Same x ⟨u,Q,q⟩) (r : Same y ⟨w,Q,q⟩) :
    Same ⟨w-u,Q,q⟩ (EndpointMotion.add y (OrientedCut.neg x)) := by
  change x.v*Q=u*x.d at l
  change y.v*Q=w*y.d at r
  change (w-u)*(y.d*x.d)=(y.v*x.d + -x.v*y.d)*Q
  rw [timesComm (-x.v),timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg,
    subTimes,subTimes,←slide w,timesComm y.d x.d,←slide u,←l,←r]
  rw [slide y.v,timesComm Q x.d,←slide y.v,slide x.v,timesComm Q y.d,←slide x.v]


private theorem one_grid (s : Supply (atPoint P a))
    (pa : Same (left p) a) (pb : Same (right p) b)
    (A : Table (Sat G) p) (u : Safe P p A j) (m : Nat) :
    ∃ Q : Int, ∃ q : 0<Q, ∃ f : Nat → Int, Ledger A j Q f ∧
      ∃ y, Late (increment P a b) m y ∧ Same ⟨f p.last-f 0,Q,q⟩ y := by
  let V := fun i => atPoint P ⟨p.node i,p.stock,p.stockPos⟩
  let E := fun (i : Nat) (x y : Value) =>
    ∀ Q : Int, ∀ q : 0<Q, ∀ r t : Int, Same x ⟨r,Q,q⟩ → Same y ⟨t,Q,q⟩ →
      Cell p.stock A.S Q j (p.node (i+1)-p.node i) (A.val i) (t-r)
  have sv : Supply (V 0) := by
    intro i
    obtain ⟨x,t⟩ := s i
    exact ⟨x,move (show Same a (left p) from pa.symm) t⟩

  obtain ⟨f,l,r,v⟩ := chain V E sv p.last u m
  let d := fun i => (f i).d
  let Q := TableSupply.product d (p.last+1)
  have q : 0<Q := TableSupply.product_pos d _ (fun i => (f i).pos)
  let z := fun i => (f i).v*TableSupply.complement d i (p.last+1)
  have eq (i : Nat) (hi : i≤p.last) : Same (f i) ⟨z i,Q,q⟩ := by
    change (f i).v*Q=(f i).v*TableSupply.complement d i (p.last+1)*d i
    rw [slide,timesComm (TableSupply.complement d i _),TableSupply.factor d i _ (Nat.lt_succ_of_le hi)]
  refine ⟨Q,q,z,fun i hi => v _ hi _ q _ _ (eq i (Nat.le_of_lt hi)) (eq (i+1) hi),
    _,PrimitiveIncrement.late.mpr ⟨f p.last,f 0,move pb r,move pa l,rfl⟩,?_⟩
  exact ends q (eq 0 (Nat.zero_le _)) (eq _ (Nat.le_refl _))


private theorem twice (hk : 0<k) : 0<2*k := mulPos (positive 1) hk

private theorem nearSame (hk : 0<k) (e : Same x y) : Near k x y := by
  unfold Same at e
  constructor
  · intro h
    have t := RelationalTail.pos hk h
    rw [e] at t
    exact noLt (refl _) t
  · intro h
    have t := RelationalTail.pos hk h
    rw [e] at t
    exact noLt (refl _) t

private theorem join {z : Value} (i : Near (2*k) x y) (l : Near (2*k) y z) :
    Near k x z :=
  ⟨fun e => l.1 ((RelationalTail.split e y).resolve_left i.1),
    fun e => i.2 ((RelationalTail.split e y).resolve_left l.2)⟩


private theorem monotone {i : Int} (h : 0<k) (e : k≤i) (s : Sep k x y) : Sep i x y :=
  tri s (rightScale ((gap _ _).mp (RelationalTail.pos h s)) e)

private theorem weaken {i : Int} (h : 0<k) (e : k≤i) (s : Near i x y) : Near k x y :=
  ⟨fun f => s.1 (monotone h e f),fun f => s.2 (monotone h e f)⟩


private theorem cast_le {i j : Nat} (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  have p : Int.ofNat i + Int.ofNat (j-i) = Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j - Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _



theorem mixed (ab : WindowSlope.le a b) (s : Supply (atPoint P a))
    (c : Cauchy (increment P a b)) (hk : 0<k) :
    ∃ n, ∀ x y, Late (gauge P G a b) n x → Late (increment P a b) n y → Near k x y := by
  have t := twice (twice hk)
  obtain ⟨n,e⟩ := oneRep t
  obtain ⟨m,g⟩ := c _ (twice hk)
  refine ⟨n+m,?_⟩
  rintro x y ⟨i,ni,p,pa,pb,A,fine,_,rfl⟩ v
  obtain ⟨Q,q,f,w,z,zf,same⟩ := one_grid s pa pb A fine m
  have h := cast_le (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) ni))
  rw [←e] at h
  have u := weaken t h (ReverseWindow.estimate (positive i) ab pa pb A f q w)
  have yf := lower_cutoff (Nat.le_add_left _ _) v
  exact join (join u (nearSame t same)) ⟨g _ _ yf zf,g _ _ zf yf⟩

theorem agree (ab : WindowSlope.le a b) (s : Supply (atPoint P a))
    (c : Cauchy (increment P a b)) :
    Agree (gauge P G a b) (increment P a b) := by
  constructor <;> intro k hk <;> obtain ⟨n,t⟩ := mixed (G:=G) ab s c hk
  · exact ⟨n,fun _ _ i j => (t _ _ i j).2⟩
  · exact ⟨n,fun _ _ i j => (t _ _ j i).1⟩

theorem reverse (ab : WindowSlope.le a b)
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (hit : Supply (gauge P G a b)) :
    Cauchy (gauge P G a b) ∧ CutShape.IsCut (gauge P G a b) ∧
    ∀ p, (Lower (gauge P G a b) p ↔ Lower (increment P a b) p) ∧
      (Upper (gauge P G a b) p ↔ Upper (increment P a b) p) := by
  have e := agree (G:=G) ab l (PrimitiveIncrement.below cr cl)
  have t := PrimitiveIncrement.supply r l
  have d := (NamedGraph.trans t e ⟨e.2,e.1⟩).1
  exact ⟨d,CleanCut.cut hit d,FixedSorted.both hit t e⟩

theorem ordinary (ab : WindowSlope.le a b)
    (l : Supply (atPoint P a)) (r : Supply (atPoint P b))
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b))
    (hit : Supply (gauge P G a b)) (cw : Cauchy (window G a b)) :
    ∀ p, (Lower (window G a b) p ↔ Lower (increment P a b) p) ∧
      (Upper (window G a b) p ↔ Upper (increment P a b) p) := by
  have sw : Supply (window G a b) := fun i => let ⟨x,h⟩ := hit i; ⟨x,inclusion h⟩
  have u : Agree (window G a b) (gauge P G a b) := by
    constructor <;> intro k hk <;> obtain ⟨n,t⟩ := cw k hk
    · exact ⟨n,fun _ _ h i => t _ _ h (inclusion i)⟩
    · exact ⟨n,fun _ _ h i => t _ _ (inclusion h) i⟩
  exact FixedSorted.both sw (PrimitiveIncrement.supply r l)
    (NamedGraph.trans hit u (agree ab l (PrimitiveIncrement.below cr cl)))

#print axioms mixed
#print axioms agree
#print axioms reverse
#print axioms ordinary

-- A gauge is a relation on tag and requested radius; each occurrence
-- may use a different admissible radius. No selection function.
def Cover (G : Value → Value → Prop) (a b : Value) (R : Value → Nat → Prop) :=
  ∀ n : Nat, ∃ p : Native, Same (left p) a ∧ Same (right p) b ∧
    ∃ A : Table (Sat G) p, (Int.ofNat n+1)*A.h<p.stock ∧
      ∀ i, i<p.last → ∃ m, R ⟨A.tag i,p.stock,p.stockPos⟩ m ∧
        (Int.ofNat m+1)*(A.tag i-p.node i)<p.stock ∧
        (Int.ofNat m+1)*(p.node (i+1)-A.tag i)<p.stock

-- Endpoint derivative only. A gauge that works at every rational point
-- need not cover the interval; the Cover field is substantive.
def Adapted (P : Value → Family) (G : Value → Value → Prop) (a b : Value) :=
  ∀ j : Int, ∀ hj : 0<j, ∃ R : Value → Nat → Prop, Cover G a b R ∧
    ∀ D S : Int, ∀ d : 0<D, ∀ s : 0<S, ∀ l r t v : Int,
    a.v*D≤l*a.d → r*b.d≤b.v*D → l<r → (t=l ∨ t=r) →
    ∀ m, R ⟨t,D,d⟩ m → (Int.ofNat m+1)*(r-l)<D →
    Sat G ⟨t,D,d⟩ ⟨v,S,s⟩ →
    let W := PrimitiveIncrement.difference (atPoint P ⟨r,D,d⟩) (atPoint P ⟨l,D,d⟩)
    Lower W (EndpointTest.low d s hj (r-l) v) ∧ Upper W (EndpointTest.high d s hj (r-l) v)

private theorem idle {D S v : Int} (L : Family) : Step L L D S j 0 v := by
  intro m
  refine ⟨m,fun x hx => ⟨x,hx,?_⟩⟩
  intro Q q u w e f
  change x.v*Q=u*x.d at e
  change x.v*Q=w*x.d at f
  have g : x.d*w=x.d*u := by rw [timesComm x.d w,timesComm x.d u,←e,←f]
  have eq := anti (unscale x.pos (show x.d*w≤x.d*u from g ▸ refl _))
    (unscale x.pos (show x.d*u≤x.d*w from g ▸ refl _))
  unfold Cell
  rw [eq,diag,zeroTimes,zeroTimes,zeroTimes,zeroTimes,diag,Int.mul_zero]
  exact ⟨refl _,refl _⟩


private theorem mono (p : Native) {i j : Nat} (a : i≤j) (b : j≤p.last) :
    p.node i≤p.node j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero a]; exact refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le a with
    | inl e => rw [e]; exact refl _
    | inr d => exact tri (ih (Nat.le_of_lt_succ d) (Nat.le_of_lt b)) (p.ordered _ b)




theorem supplied (ab : WindowSlope.le a b) (h : Adapted P G a b)
    (sp : EndpointTest.Supplied P a b) : Supply (gauge P G a b) := by
  intro n
  let j := precision (Int.ofNat n+1) a b
  have hj : 0<j := ReverseWindow.prec_pos (positive n) ab
  obtain ⟨R,c,t⟩ := h j hj
  obtain ⟨p,pa,pb,A,fine,grid⟩ := c n
  refine ⟨_,n,Nat.le_refl _,p,pa,pb,A,?_,fine,rfl⟩
  intro i hi
  obtain ⟨m,ok,zl,zr⟩ := grid i hi
  obtain ⟨il,ir⟩ := A.inside i hi
  have al : a.v*p.stock≤p.node i*a.d := by
    change p.node 0*a.d=a.v*p.stock at pa
    rw [←pa]
    exact rightScale a.pos (mono p (Nat.zero_le _) (Nat.le_of_lt hi))
  have rb : p.node (i+1)*b.d≤b.v*p.stock := by
    change p.node p.last*b.d=b.v*p.stock at pb
    rw [←pb]
    exact rightScale b.pos (mono p hi (Nat.le_refl _))
  have at' := tri al (rightScale a.pos il)
  have tb := tri (rightScale b.pos ir) rb
  have first : Step (node P p (p.node i)) (node P p (A.tag i))
      p.stock A.S j (A.tag i-p.node i) (A.val i) := by
    by_cases q : p.node i<A.tag i
    · obtain ⟨l,u⟩ := t _ _ p.stockPos A.pos _ _ _ _ al tb q (.inr rfl) m ok zl (A.valid i hi)
      exact EndpointTest.step (sp ⟨A.tag i,p.stock,p.stockPos⟩ at' tb) l u
    rw [anti il (order q),diag]
    exact idle _
  have last : Step (node P p (A.tag i)) (node P p (p.node (i+1)))
      p.stock A.S j (p.node (i+1)-A.tag i) (A.val i) := by
    by_cases q : A.tag i<p.node (i+1)
    · obtain ⟨l,u⟩ := t _ _ p.stockPos A.pos _ _ _ _ at' rb q (.inl rfl) m ok zr (A.valid i hi)
      exact EndpointTest.step (sp ⟨p.node (i+1),p.stock,p.stockPos⟩
        (tri at' (rightScale a.pos ir)) rb) l u
    rw [anti ir (order q),diag]
    exact idle _
  exact EndpointTest.glue first last

theorem adapted_reverse (ab : WindowSlope.le a b) (h : Adapted P G a b)
    (sp : EndpointTest.Supplied P a b)
    (cl : Cauchy (atPoint P a)) (cr : Cauchy (atPoint P b)) :
    Cauchy (gauge P G a b) ∧ CutShape.IsCut (gauge P G a b) ∧
    ∀ p, (Lower (gauge P G a b) p ↔ Lower (increment P a b) p) ∧
      (Upper (gauge P G a b) p ↔ Upper (increment P a b) p) :=
  reverse ab (sp _ (refl _) ab) (sp _ ab (refl _)) cl cr (supplied ab h sp)

#print axioms supplied
#print axioms adapted_reverse
end GaugeWindow
