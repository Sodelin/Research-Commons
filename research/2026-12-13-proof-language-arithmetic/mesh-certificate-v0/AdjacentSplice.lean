import IntegralReadouts
set_option autoImplicit false
namespace AdjacentSplice
open PairArithmetic SignedOrderCore CoordinateStocks ModulusZone ArbitraryTag OverlayGeometry

def Same (x y : Value) : Prop := x.v*y.d = y.v*x.d

-- Remove any dependence on the encoding, without claiming the original
-- graph accepted re-encodings. No new numerical points or readings.
def Sat (G : Value → Value → Prop) (x y : Value) :=
  ∃ u v, G u v ∧ Same u x ∧ Same v y

def glue (n : Nat) (f g : Nat → Int) (i : Nat) :=
  if i<n then f i else g (i-n)

private theorem left {n i : Nat} (h : i<n) (f g : Nat → Int) :
    glue n f g i = f i := if_pos h

private theorem right (n i : Nat) (f g : Nat → Int) :
    glue n f g (n+i) = g i := by
  have l := Nat.le_add_right n i
  have can (a b c : Nat) (eq : a+b=a+c) : b=c := by
    induction a with
    | zero => rw [Nat.zero_add,Nat.zero_add] at eq; exact eq
    | succ a ih => rw [Nat.succ_add,Nat.succ_add] at eq; exact ih (Nat.succ.inj eq)
  have k : n+i-n=i := can _ _ _ (cut l)
  rw [glue,if_neg (Nat.not_lt_of_ge l),k]

private theorem eitherCell {n m : Nat} (P : Nat → Prop)
    (p : ∀ i, i<n → P i) (q : ∀ j, j<m → P (n+j)) :
    ∀ k, k<n+m → P k := by
  intro k hk
  cases Nat.lt_or_ge k n with
  | inl h => exact p _ h
  | inr h =>
    have h' := cut h
    have t := q (k-n) (Nat.lt_of_add_lt_add_left (by rw [h']; exact hk))
    rw [h'] at t
    exact t

variable {p q : Native} {G : Value → Value → Prop}
def Adj (p q : Native) : Prop := p.node p.last*q.stock=q.node 0*p.stock

def nodes (p q : Native) :=
  glue p.last (fun i => p.node i*q.stock) (fun j => q.node j*p.stock)

private theorem nodeL (a : Adj p q) {i : Nat} (h : i≤p.last) :
    nodes p q i = p.node i*q.stock := by
  cases Nat.eq_or_lt_of_le h with
  | inl e => subst i; exact (right p.last 0 _ _).trans (Eq.symm a)
  | inr l => exact left l _ _

private theorem nodeR (p q : Native) (j : Nat) :
    nodes p q (p.last+j) = q.node j*p.stock := right _ _ _ _

def joined (a : Adj p q) : Native where
  stock := p.stock*q.stock
  stockPos := mulPos p.stockPos q.stockPos
  last := p.last+q.last
  node := nodes p q
  ordered := by
    apply eitherCell
    · intro i hi
      rw [nodeL a (Nat.le_of_lt hi),nodeL a hi]
      exact rightScale q.stockPos (p.ordered i hi)
    · intro j hj
      rw [Nat.add_assoc,nodeR p q j,nodeR p q (j+1)]
      exact rightScale p.stockPos (q.ordered j hj)

theorem ends (a : Adj p q) :
    (joined a).node 0=p.node 0*q.stock ∧
    (joined a).node (joined a).last=q.node q.last*p.stock :=
  ⟨nodeL a (Nat.zero_le _),nodeR p q q.last⟩

private theorem scaled (x d s : Int) : x*(d*s)=(x*s)*d := by
  rw [slide,timesComm d]

def tags (A : Table G p) (B : Table G q) :=
  glue p.last (fun i => A.tag i*q.stock) (fun j => B.tag j*p.stock)
def vals (A : Table G p) (B : Table G q) :=
  glue p.last (fun i => A.val i*B.S) (fun j => B.val j*A.S)

def splice (a : Adj p q) (A : Table G p) (B : Table G q)
    (H : Int) (hL : A.h*q.stock≤H) (hR : B.h*p.stock≤H) : Table (Sat G) (joined a) where
  S := A.S*B.S
  pos := mulPos A.pos B.pos
  h := H
  tag := tags A B
  val := vals A B
  inside := by
    change ∀ i, i<p.last+q.last → nodes p q i ≤ tags A B i ∧ tags A B i ≤ nodes p q (i+1)
    apply eitherCell
    · intro i hi
      rw [nodeL a (Nat.le_of_lt hi),nodeL a hi,tags,left hi]
      exact ⟨rightScale q.stockPos (A.inside i hi).1,rightScale q.stockPos (A.inside i hi).2⟩
    · intro j hj
      rw [Nat.add_assoc,nodeR p q j,nodeR p q (j+1),tags,right]
      exact ⟨rightScale p.stockPos (B.inside j hj).1,rightScale p.stockPos (B.inside j hj).2⟩
  mesh := by
    change ∀ i, i<p.last+q.last → nodes p q (i+1)-nodes p q i≤H
    apply eitherCell
    · intro i hi
      rw [nodeL a (Nat.le_of_lt hi),nodeL a hi,←subTimes]
      exact tri (rightScale q.stockPos (A.mesh i hi)) hL
    · intro j hj
      rw [Nat.add_assoc,nodeR p q j,nodeR p q (j+1),←subTimes]
      exact tri (rightScale p.stockPos (B.mesh j hj)) hR
  valid := by
    apply eitherCell (n:=p.last) (m:=q.last)
    · intro i hi
      refine ⟨_,_,A.valid i hi,?_,?_⟩
      · change A.tag i*(p.stock*q.stock)=tags A B i*p.stock
        rw [tags,left hi,scaled]
      · change A.val i*(A.S*B.S)=vals A B i*A.S
        rw [vals,left hi,scaled]
    · intro j hj
      refine ⟨_,_,B.valid j hj,?_,?_⟩
      · change B.tag j*(p.stock*q.stock)=tags A B (p.last+j)*q.stock
        rw [tags,right,timesComm p.stock q.stock,scaled]
      · change B.val j*(A.S*B.S)=vals A B (p.last+j)*B.S
        rw [vals,right,timesComm A.S B.S,scaled]

private theorem joinRoll (n m : Nat) (f g u : Nat → Int) (d e : Int)
    (l : ∀ i, i<n → u i=f i*d) (r : ∀ j, j<m → u (n+j)=g j*e) :
    roll u (n+m) = roll f n*d + roll g m*e := by
  induction m with
  | zero =>
    rw [Nat.add_zero,roll,zeroTimes,Int.add_zero]
    clear r
    induction n with
    | zero => exact (zeroTimes _).symm
    | succ n ih =>
      rw [roll,roll,distributeLeft,ih (fun i hi => l i (Nat.lt_trans hi (Nat.lt_succ_self n))),
        l n (Nat.lt_succ_self n)]
  | succ m ih =>
    rw [Nat.add_succ,roll,roll,ih (fun j hj => r j (Nat.lt_trans hj (Nat.lt_succ_self m))),
      r m (Nat.lt_succ_self m),distributeLeft,asc]

theorem score_join (a : Adj p q) (A : Table G p) (B : Table G q) :
    CoordinateStocks.score (joined a) (vals A B) =
    CoordinateStocks.score p A.val*(q.stock*B.S) + CoordinateStocks.score q B.val*(p.stock*A.S) := by
  unfold CoordinateStocks.score
  apply joinRoll p.last q.last
  · intro i hi
    dsimp only [joined,vals]
    rw [left hi,nodeL a hi,nodeL a (Nat.le_of_lt hi),←subTimes,slide,switch q.stock,←slide]
  · intro j hj
    dsimp only [joined,vals]
    rw [right,Nat.add_assoc,nodeR p q j,nodeR p q (j+1),←subTimes,slide,switch p.stock,←slide]

def read {F : Value → Value → Prop} {r : Native} (A : Table F r) : Value :=
  ⟨CoordinateStocks.score r A.val,r.stock*A.S,mulPos r.stockPos A.pos⟩

def plus (x y : Value) : Value :=
  ⟨x.v*y.d+y.v*x.d,x.d*y.d,mulPos x.pos y.pos⟩

theorem exact_join (a : Adj p q) (A : Table G p) (B : Table G q)
    (H : Int) (hL : A.h*q.stock≤H) (hR : B.h*p.stock≤H) :
    read (splice a A B H hL hR) = plus (read A) (read B) := by
  have d : p.stock*q.stock*(A.S*B.S)=p.stock*A.S*(q.stock*B.S) := by
    rw [slide,switch q.stock,←slide]
  unfold read plus
  dsimp only [splice]
  rw [score_join a A B]
  have pack (x u v : Int) (h : 0<u) (k : 0<v) (e : u=v) :
      (⟨x,u,h⟩ : Value) = ⟨x,v,k⟩ := by subst v; rfl
  exact pack _ _ _ _ _ d

-- Admissibility by physical width, not a chosen grid or sampling law.
def Output (F : Value → Value → Prop) (r : Native) (k : Int) (x : Value) :=
  ∃ T : Table F r, k*T.h<r.stock ∧ read T=x

theorem implicit_join (a : Adj p q) {x y : Value} {k : Int}
    (u : Output G p k x) (v : Output G q k y) :
    Output (Sat G) (joined a) k (plus x y) := by
  obtain ⟨A,ha,rfl⟩ := u
  obtain ⟨B,hb,rfl⟩ := v
  have l := ltScale q.stockPos ha
  have r := ltScale p.stockPos hb
  rw [switch q.stock k,timesComm q.stock A.h,timesComm q.stock p.stock] at l
  rw [switch p.stock k,timesComm p.stock B.h] at r
  by_cases c : A.h*q.stock < B.h*p.stock
  · exact ⟨splice a A B _ (weak c) (refl _),r,exact_join a A B _ (weak c) (refl _)⟩
  · exact ⟨splice a A B _ (refl _) (order c),l,exact_join a A B _ (refl _) (order c)⟩

theorem supply_join (a : Adj p q) {k : Int} (u : ∃ x, Output G p k x)
    (v : ∃ y, Output G q k y) : ∃ z, Output (Sat G) (joined a) k z := by
  obtain ⟨x,hx⟩ := u
  obtain ⟨y,hy⟩ := v
  exact ⟨_,implicit_join a hx hy⟩

-- If the actual graph respects re-encoding at used points, the raw
-- graph itself suffices. This is not required by implicit_join.
theorem raw_join (a : Adj p q) {x y : Value} {k : Int}
    (respect : ∀ s t, Sat G s t → G s t)
    (u : Output G p k x) (v : Output G q k y) :
    Output G (joined a) k (plus x y) := by
  obtain ⟨T,h,e⟩ := implicit_join a u v
  exact ⟨⟨T.S,T.pos,T.h,T.tag,T.val,T.inside,T.mesh,fun i hi => respect _ _ (T.valid i hi)⟩,h,e⟩

#print axioms joined
#print axioms ends
#print axioms splice
#print axioms score_join
#print axioms exact_join
#print axioms implicit_join
#print axioms supply_join
#print axioms raw_join
end AdjacentSplice
