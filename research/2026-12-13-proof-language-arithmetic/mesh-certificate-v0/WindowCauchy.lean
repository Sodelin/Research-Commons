import WindowAddition
import OrdinateStock
set_option autoImplicit false
namespace WindowCauchy
open ModulusZone CoordinateStocks AdjacentSplice SignedOrderCore PairArithmetic WindowAddition ArbitraryTag

variable {G : Value → Value → Prop} {a b : Value} {L k : Int} {p q : Native}

-- Cross-cleared window width, preserving actual unreduced endpoint stocks.
theorem width (pa : Same (left p) a) (pb : Same (right p) b) (q : Native) :
    (b.d*a.d)*(finish p q-start p q)=(p.stock*q.stock)*delta b a := by
  change p.node 0*a.d=a.v*p.stock at pa
  change p.node p.last*b.d=b.v*p.stock at pb
  unfold finish start delta
  have swap {u v r s : Int} (eq : u*v=r*p.stock) :
      (v*s)*(u*q.stock)=(p.stock*q.stock)*(r*s) := by
    calc
      _ = (u*v)*(q.stock*s) := by rw [slide,switch s u,switch v u,timesComm s q.stock,←slide]
      _ = (r*p.stock)*(q.stock*s) := by rw [eq]
      _ = _ := by rw [slide,slide p.stock q.stock,switch r p.stock,switch r q.stock]
  rw [timesSub,timesSub,swap pb,timesComm b.d a.d,swap pa]

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i ≤ Int.ofNat j := by
  have p : Int.ofNat i + Int.ofNat (j-i) = Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j - Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

private theorem dominate (x : Int) (n : Nat) (h : x.toNat≤n) : x≤Int.ofNat n := by
  cases x with
  | ofNat u => exact castLe h
  | negSucc u =>
    have g : Int.negSucc u<0 := by
      apply (gap _ _).mpr
      rw [Int.sub_eq_add_neg,comm,Int.add_zero]
      exact positive u
    exact tri (weak g) (castLe (Nat.zero_le n))

-- Smallest n for which 2*k*L*width ≤ n+1, after clearing denominators.
def cutoff (k L : Int) (a b : Value) := ((2*k*L*delta b a-1)/(b.d*a.d)).toNat

theorem ready {n : Nat} (c : cutoff k L a b≤n) :
    2*k*L*delta b a≤(b.d*a.d)*(Int.ofNat n+1) := by
  have p := mulPos b.pos a.pos
  have h := (OrdinateStock.signedBand (2*k*L*delta b a-1) _ p).2
  let z := 2*k*L*delta b a
  change z-1+1≤b.d*a.d*((z-1)/(b.d*a.d)+1) at h
  rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero] at h
  exact tri h (scale p (orderJoin (dominate _ n c) (refl 1)))

private theorem below_cast {x : Int} {n : Nat} (h : n<x.toNat) : Int.ofNat n+1 ≤ x := by
  cases x with
  | ofNat i => exact castLe (show n+1≤i from h)
  | negSucc i => exact False.elim (Nat.not_lt_zero n h)

-- Exact for the sufficient mesh test; not a lower bound for a particular G.
theorem cutoff_iff {n : Nat} : cutoff k L a b≤n ↔
    2*k*L*delta b a≤(b.d*a.d)*(Int.ofNat n+1) := by
  refine ⟨ready,fun h => Nat.le_of_not_lt (fun bad => ?_)⟩
  have p := mulPos b.pos a.pos
  have q := (OrdinateStock.signedBand (2*k*L*delta b a-1) _ p).1
  have f := tri (tri h (scale p (below_cast bad))) q
  have l (x : Int) : x-1<x := by
    change x-1+1≤x
    rw [Int.sub_eq_add_neg,asc,comm (-1),inverse,Int.add_zero]
    exact refl _
  exact noLt f (l _)

-- An empty grid is allowed to have even a negative declared mesh.
-- It necessarily represents a zero-width interval.
private theorem fine (pa : Same (left p) a) (pb : Same (right p) b)
    (A : Table G p) (n : Nat) (c : (cutoff k L a b)≤n)
    (h : (Int.ofNat n+1)*A.h<p.stock) :
    2*k*L*delta b a*A.h<(b.d*a.d)*p.stock := by
  have epos := mulPos b.pos a.pos
  by_cases t : 0<A.h
  · have w := rightScale t (ready c)
    rw [slide (b.d*a.d)] at w
    exact weakStrict w (ltScale epos h)
  by_cases e : p.last=0
  · have z : Same (right p) a := by unfold right;rw [e];exact pa
    have s : Same b a := same_trans (show Same b (right p) from pb.symm) z
    rw [delta,show b.v*a.d=a.v*b.d from s,diag,Int.mul_zero,zeroTimes]
    exact mulPos epos p.stockPos
  have u := A.mesh 0 (Nat.pos_of_ne_zero e)
  have r := p.ordered 0 (Nat.pos_of_ne_zero e)
  have w := orderJoin r (refl (-(p.node 0)))
  rw [inverse] at w
  have hh := anti (order t) (tri w u)
  rw [hh,Int.mul_zero]
  exact mulPos epos p.stockPos

private theorem average {a b c : Int} (p : a+a<c) (q : b+b<c) : a+b<c := by
  have t := weakStrict (orderJoin (weak p) (refl (b+b))) (show c+(b+b)<c+c by
    change c+(b+b)+1 ≤ c+c
    rw [asc]
    exact orderJoin (refl c) q)
  rw [shuffle a a b b] at t
  apply ltUnscale (positive 1)
  change (1+1:Int)*(a+b)<(1+1:Int)*c
  rw [distributeLeft,distributeLeft,Int.one_mul,Int.one_mul]
  exact t

private theorem small {N P Q E h j : Int} (p : 0<P) (q : 0<Q)
    (x : 2*k*L*N*h<E*P) (y : 2*k*L*N*j<E*Q) :
    k*(N*(L*(h*Q+j*P)))<E*(P*Q) := by
  have m := ltScale q x
  have n := ltScale p y
  have twice (a d : Int) : d*(2*k*L*N*a)=k*(N*(L*(a*d)))+k*(N*(L*(a*d))) := by
    rw [slide,slide,slide,switch d 2,switch d k,switch d L,switch d N,
      timesComm d a,switch L N,show (2:Int)=1+1 by rfl,distributeLeft,Int.one_mul]
  rw [twice,switch Q E,timesComm Q P] at m
  rw [twice,switch P E] at n
  rw [distribute L,distribute N,distribute k]
  exact average m n

private theorem deduce {D T W E N H Z : Int}
    (d : 0<D) (t : 0<T) (e : 0<E) (hk : 0<k)
    (w : E*W=D*N) (bound : D*Z≤W*(T*(L*H)))
    (sm : k*(N*(L*H))<E*D) :
    k*Z<D*T := by
  have s := scale e bound
  rw [switch E D,←slide E W,w,slide D N] at s
  have u := scale hk (unscale d s)
  rw [switch k E,switch N T,switch k T] at u
  have v := ltScale t sm
  rw [switch T E,timesComm T D] at v
  exact ltUnscale e (weakStrict u v)

-- No assumption of supply, nonnegative width, or even nonempty grids.
-- Any two reported points at independently chosen later scales are close.
theorem pair_bound (lip : Lip G L) (hk : 0<k) {x y : Value}
    (s : RelationalTail.Late (window G a b) (cutoff k L a b) x)
    (t : RelationalTail.Late (window G a b) (cutoff k L a b) y) :
    k*(x.v*y.d-y.v*x.d)<y.d*x.d := by
  obtain ⟨n,hn,p,pa,pb,A,ha,rfl⟩ := s
  obtain ⟨m,hm,q,qa,qb,B,hb,rfl⟩ := t
  have same : SameInterval p q :=
    ⟨same_trans pa (show Same a (left q) from qa.symm),
     same_trans pb (show Same b (right q) from qb.symm)⟩
  have z := (ArbitraryTag.both (lip_sat lip) same A B).2
  have sm := small p.stockPos q.stockPos (fine pa pb A n hn ha) (fine qa qb B m hm hb)
  have h := deduce (mulPos p.stockPos q.stockPos) (mulPos A.pos B.pos) (mulPos b.pos a.pos)
    hk (width pa pb q) z sm
  dsimp only [AdjacentSplice.read]
  rw [timesComm (q.stock*B.S),slide p.stock A.S,switch A.S q.stock,←slide p.stock q.stock,
    ←slide (CoordinateStocks.score p A.val),timesComm (_*q.stock) B.S,
    ←slide (CoordinateStocks.score q B.val),timesComm (_*p.stock) A.S]
  exact h

theorem cauchy (lip : Lip G L) (a b : Value) : RelationalTail.Cauchy (window G a b) := by
  intro k hk
  exact ⟨(cutoff k L a b),fun _ _ s t bad => noLt bad (pair_bound lip hk s t)⟩

#print axioms cutoff_iff
#print axioms ready
#print axioms width
#print axioms pair_bound
#print axioms cauchy
end WindowCauchy
