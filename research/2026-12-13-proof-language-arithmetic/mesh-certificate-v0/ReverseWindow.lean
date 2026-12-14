import PrimitiveIncrement
import CleanCut
set_option autoImplicit false
namespace ReverseWindow
open ModulusZone (Value)
open RelationalTail SignedOrderCore PairArithmetic WindowAddition
open CoordinateStocks ArbitraryTag OverlayGeometry
open AdjacentSplice (Same Sat delta)
open NamedGraph (Agree)
open MovingWindow (Near)

-- At each cell: |width * tag value - primitive increment| ≤ width / j.
-- P and S are the coordinate and tag stocks. Q is the independent stock
-- of the finite ledger recording primitive values at the grid nodes.
def Cell (P S Q j width value change : Int) :=
  j*(width*value*Q-change*(P*S)) ≤ width*(S*Q) ∧
  j*(change*(P*S)-width*value*Q) ≤ width*(S*Q)

variable {G : Value → Value → Prop} {a b x y : Value} {p : Native}
variable {k j Q : Int} {F : Family}

def Ledger (A : Table G p) (j Q : Int) (f : Nat → Int) :=
  ∀ i, i<p.last → Cell p.stock A.S Q j (p.node (i+1)-p.node i)
    (A.val i) (f (i+1)-f i)

def Error (j u v d : Int) := j*(u-v)≤d ∧ j*(v-u)≤d

private theorem merge {u v d x y z : Int}
    (a : Error j u v d) (b : Error j x y z) : Error j (u+x) (v+y) (d+z) := by
  unfold Error
  rw [←subJoin,distribute,←subJoin,distribute]
  exact ⟨orderJoin a.1 b.1,orderJoin a.2 b.2⟩

theorem telescope_grid (A : Table G p) (f : Nat → Int) (h : Ledger A j Q f) :
    Error j (CoordinateStocks.score p A.val*Q)
      ((f p.last-f 0)*(p.stock*A.S)) ((p.node p.last-p.node 0)*(A.S*Q)) := by
  let w := fun i => p.node (i+1)-p.node i
  have aux (n : Nat) (hn : n≤p.last) :
      Error j (roll (fun i => w i*A.val i) n*Q) ((f n-f 0)*(p.stock*A.S))
        ((p.node n-p.node 0)*(A.S*Q)) := by
    induction n with
    | zero =>
      rw [roll,diag,diag,zeroTimes,zeroTimes,zeroTimes]
      unfold Error
      rw [diag,Int.mul_zero]
      exact ⟨refl _,refl _⟩
    | succ n ih =>
      have e := merge (ih (Nat.le_of_lt hn)) (show Error j (w n*A.val n*Q)
        ((f (n+1)-f n)*(p.stock*A.S)) (w n*(A.S*Q)) from h _ hn)
      dsimp only [w] at e
      rw [←distributeLeft,←distributeLeft,←distributeLeft,close,close] at e
      exact e
  exact aux _ (Nat.le_refl _)

private theorem width (pa : Same (left p) a) (pb : Same (right p) b) :
    (b.d*a.d)*(p.node p.last-p.node 0)=p.stock*delta b a := by
  change p.node 0*a.d=a.v*p.stock at pa
  change p.node p.last*b.d=b.v*p.stock at pb
  have e {x y d : Int} (h : x*d=y*p.stock) (t : Int) : d*t*x=p.stock*(y*t) := by
    rw [timesComm _ x,←slide,h,timesComm y,slide]
  rw [delta,timesSub,timesSub,e pb,timesComm b.d a.d,e pa]


private theorem one (x : Int) : 1*x=x := by
  have e := next 0 x
  change 1*x=0*x+x at e
  rw [zeroTimes,comm 0,Int.add_zero] at e
  exact e

def precision (k : Int) (a b : Value) := k*delta b a+1

theorem ready (hk : 0<k) (pa : Same (left p) a) (pb : Same (right p) b) :
    k*(p.node p.last-p.node 0)<precision k a b*p.stock := by
  have ord (i : Nat) (h : i≤p.last) : p.node 0≤p.node i := by
    induction i with
    | zero => exact refl _
    | succ i ih => exact tri (ih (Nat.le_of_lt h)) (p.ordered _ h)
  have w := orderJoin (ord p.last (Nat.le_refl _)) (refl (-p.node 0))
  rw [inverse] at w
  have up := mulPos b.pos a.pos
  have l : p.node p.last-p.node 0≤(b.d*a.d)*(p.node p.last-p.node 0) := by
    by_cases t : 0<p.node p.last-p.node 0
    · have q := rightScale t (show 1≤b.d*a.d from up)
      rw [one] at q
      exact q
    rw [anti (order t) w,Int.mul_zero];exact refl _
  rw [width pa pb,timesComm p.stock] at l
  have q := scale hk l
  rw [←slide] at q
  exact weakStrict q (by
    rw [timesComm (k*delta b a),timesComm (precision k a b)]
    exact ltScale p.stockPos (show k*delta b a<k*delta b a+1 from refl _))

theorem prec_pos (hk : 0<k) (ab : WindowSlope.le a b) : 0<precision k a b := by
  have z := orderJoin ab (refl (-(a.v*b.d)))
  rw [inverse] at z
  have u := scale hk z
  rw [Int.mul_zero] at u
  exact orderJoin u (refl 1)

private theorem clear {W P S u : Int} (hs : 0<S) (hq : 0<Q) (hk : 0<k)
    (hj : 0<j) (e : k*W<j*P) (d : j*u≤W*(S*Q)) : k*u<(P*S)*Q := by
  have v := scale hk d
  have l := ltScale (mulPos hs hq) e
  rw [switch k j,←slide k W] at v
  rw [timesComm (S*Q),timesComm (S*Q),slide j P,←slide P S] at l
  exact ltUnscale hj (weakStrict v l)

theorem estimate (hk : 0<k) (ab : WindowSlope.le a b)
    (pa : Same (left p) a) (pb : Same (right p) b)
    (A : Table G p) (f : Nat → Int) (q : 0<Q)
    (h : Ledger A (precision k a b) Q f) :
    Near k (AdjacentSplice.read A) ⟨f p.last-f 0,Q,q⟩ := by
  have e := telescope_grid A f h
  have applyE := fun {u : Int} => clear (u:=u) A.pos q hk (prec_pos hk ab) (ready hk pa pb)
  constructor
  · intro t
    exact noLt t (applyE e.2)
  · intro t
    have v := applyE e.1
    rw [timesComm (p.stock*A.S) Q] at v
    exact noLt t v

#print axioms telescope_grid
#print axioms estimate

-- The derivative ledger may depend on the whole finite grid. Its two
-- endpoints must realize a genuinely late increment, not an arbitrary
-- nearby number. No common cutoff for primitive readings is requested.
def Remainder (G : Value → Value → Prop) (a b : Value) (F : Family) :=
  ∀ j : Int, 0<j → ∃ n, ∀ p : Native, Same (left p) a → Same (right p) b →
    ∀ A : Table (Sat G) p, (Int.ofNat n+1)*A.h<p.stock →
      ∀ m, ∃ Q : Int, ∃ q : 0<Q, ∃ f : Nat → Int, Ledger A j Q f ∧
        ∃ y, Late F m y ∧ Same ⟨f p.last-f 0,Q,q⟩ y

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

theorem mixed (ab : WindowSlope.le a b) (u : Remainder G a b F) (c : Cauchy F)
    (hk : 0<k) : ∃ n, ∀ x y, Late (window G a b) n x → Late F n y → Near k x y := by
  have t := twice (twice hk)
  obtain ⟨n,h⟩ := u _ (prec_pos t ab)
  obtain ⟨m,g⟩ := c _ (twice hk)
  refine ⟨n+m,?_⟩
  intro x y i v
  obtain ⟨p,pa,pb,A,fine,rfl⟩ := at_cutoff (lower_cutoff (Nat.le_add_right _ _) i)
  obtain ⟨Q,q,f,w,z,zf,same⟩ := h _ pa pb A fine m
  have yf := lower_cutoff (Nat.le_add_left _ _) v
  exact join (join (estimate t ab pa pb A f q w) (nearSame t same))
    ⟨g _ _ yf zf,g _ _ zf yf⟩

theorem agree (ab : WindowSlope.le a b) (u : Remainder G a b F) (c : Cauchy F) :
    Agree (window G a b) F := by
  constructor <;> intro k hk <;> obtain ⟨n,t⟩ := mixed ab u c hk
  · exact ⟨n,fun _ _ i j => (t _ _ i j).2⟩
  · exact ⟨n,fun _ _ i j => (t _ _ j i).1⟩

theorem reverse (ab : WindowSlope.le a b) {L R : Family}
    (u : Remainder G a b (PrimitiveIncrement.difference R L))
    (ls : Supply L) (rs : Supply R) (lc : Cauchy L) (rc : Cauchy R)
    (s : Supply (window G a b)) :
    Cauchy (window G a b) ∧ CutShape.IsCut (window G a b) ∧
    ∀ p, (Lower (window G a b) p ↔ Lower (PrimitiveIncrement.difference R L) p) ∧
      (Upper (window G a b) p ↔ Upper (PrimitiveIncrement.difference R L) p) := by
  have e := agree ab u (PrimitiveIncrement.below rc lc)
  have t := PrimitiveIncrement.supply rs ls
  have d := (NamedGraph.trans t e ⟨e.2,e.1⟩).1
  exact ⟨d,CleanCut.cut s d,FixedSorted.both s t e⟩

#print axioms mixed
#print axioms agree
#print axioms reverse
end ReverseWindow
