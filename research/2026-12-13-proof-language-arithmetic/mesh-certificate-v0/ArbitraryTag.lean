import CoordinateStocks
import SignedOrderCore
set_option autoImplicit false
namespace ArbitraryTag
open CoordinateStocks ModulusZone OverlayGeometry SignedOrderCore PairArithmetic

-- An extensional rational graph of ordinate readings. No global sampler
-- needs choosing here: only the actually used points need readings.
def Lip (G : Value → Value → Prop) (M : Int) :=
  ∀ x y u v, G x u → G y v → ∀ H : Int,
    -H≤x.v*y.d-y.v*x.d → x.v*y.d-y.v*x.d≤H →
    x.d*y.d*(u.v*v.d-v.v*u.d) ≤ (u.d*v.d)*(M*H)

structure Table (G : Value → Value → Prop) (p : Native) where
  S : Int
  pos : 0<S
  h : Int
  tag : Nat → Int
  val : Nat → Int
  inside : ∀ i, i<p.last → p.node i≤tag i ∧ tag i≤p.node (i+1)
  mesh : ∀ i, i<p.last → p.node (i+1)-p.node i≤h
  valid : ∀ i, i<p.last → G ⟨tag i,p.stock,p.stockPos⟩ ⟨val i,S,pos⟩

theorem affine {a b : Int} (p : Grid a b) (f : Nat → Int) (k h : Int) :
    WindowGeometry.score p (fun i => k*f i+h) =
      k*WindowGeometry.score p f + (b-a)*h := by
  have aux (n : Nat) :
      roll (fun i => (p.node (i+1)-p.node i)*(k*f i+h)) n =
        k*roll (fun i => (p.node (i+1)-p.node i)*f i) n+(p.node n-p.node 0)*h := by
    induction n with
    | zero =>
      change 0=k*0+(p.node 0-p.node 0)*h
      rw [Int.mul_zero,diag,zeroTimes,Int.add_zero]
    | succ n ih =>
      rw [roll,ih,roll,distribute (p.node (n+1)-p.node n),switch _ k,shuffle,
          ←distribute k,←distributeLeft,close]
  have z := aux p.last
  rw [p.first,p.final] at z
  exact z

private theorem subOrder {a b c d : Int} (p : a≤b) (q : c≤d) :
    a-d ≤ b-c := orderJoin p (negOrder q)

private theorem distance {a b x c d y z r s : Int}
    (p : a≤x) (q : x≤b) (u : a≤z) (v : z<b) (w : b-a ≤ r)
    (p' : c≤y) (q' : y≤d) (u' : c≤z) (v' : z<d) (w' : d-c≤s) :
    -(r+s)≤x-y ∧ x-y≤r+s := by
  have right := tri (subOrder q u) w
  have left := tri (subOrder (weak v) p) w
  have right' := tri (subOrder q' u') w'
  have left' := tri (subOrder (weak v') p') w'
  have l := orderJoin right' left
  have r' := orderJoin right left'
  rw [comm (y-z),close,comm s] at l
  rw [comm (x-z),close] at r'
  have e := negOrder l
  rw [diff] at e
  exact ⟨e,r'⟩

private theorem shift {a b c : Int} (p : a-b≤c) : a≤b+c := by
  have h := orderJoin p (refl b)
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm c] at h
  exact h

private theorem unshift {a b c : Int} (p : a≤b+c) : a-b≤c := by
  have h := orderJoin p (refl (-b))
  rw [comm b c,asc,inverse,Int.add_zero] at h
  exact h

variable {G : Value → Value → Prop} {M : Int} {p q : Native}
theorem one_sided (lip : Lip G M) (h : SameInterval p q)
    (A : Table G p) (B : Table G q) :
    let D := p.stock*q.stock
    let W := finish p q-start p q
    let H := A.h*q.stock+B.h*p.stock
    let u := CoordinateStocks.score p A.val*q.stock
    let v := CoordinateStocks.score q B.val*p.stock
    D*(B.S*u-A.S*v) ≤ W*((A.S*B.S)*(M*H)) := by
  let D := p.stock*q.stock
  let H := A.h*q.stock+B.h*p.stock
  let E := (A.S*B.S)*(M*H)
  have main : WindowGeometry.score (lift p q) (fun i => D*B.S*A.val i+0) ≤
      WindowGeometry.score (liftOther p q h) (fun j => D*A.S*B.val j+E) := by
    apply WindowGeometry.transport
    intro i hi j hj pos
    change i<p.last at hi
    change j<q.last at hj
    have x := WindowGeometry.left_witness pos
    dsimp only [lift,liftOther] at x
    have i1 := rightScale q.stockPos (A.inside i hi).1
    have i2 := rightScale q.stockPos (A.inside i hi).2
    have j1 := rightScale p.stockPos (B.inside j hj).1
    have j2 := rightScale p.stockPos (B.inside j hj).2
    have mi := rightScale q.stockPos (A.mesh i hi)
    have mj := rightScale p.stockPos (B.mesh j hj)
    rw [subTimes] at mi mj
    have dist := distance i1 i2 x.1 x.2.1 mi j1 j2 x.2.2.1 x.2.2.2 mj
    have z := lip _ _ _ _ (A.valid i hi) (B.valid j hj) H dist.1 dist.2
    change D*(A.val i*B.S-B.val j*A.S)≤E at z
    rw [timesSub,timesComm (A.val i),timesComm (B.val j),← slide,← slide] at z
    rw [Int.add_zero]
    exact shift z
  rw [affine,affine,scale_score,scale_score_other,Int.mul_zero,Int.add_zero] at main
  dsimp only [D,H,E] at main ⊢
  rw [timesSub,←slide _ B.S,←slide _ A.S]
  exact unshift main

theorem both (lip : Lip G M) (h : SameInterval p q) (A : Table G p) (B : Table G q) :
    let D := p.stock*q.stock
    let W := finish p q-start p q
    let H := A.h*q.stock+B.h*p.stock
    let u := CoordinateStocks.score p A.val*q.stock
    let v := CoordinateStocks.score q B.val*p.stock
    let err := W*((A.S*B.S)*(M*H));
    -err ≤ D*(B.S*u-A.S*v) ∧ D*(B.S*u-A.S*v) ≤ err := by
  refine ⟨?_,one_sided lip h A B⟩
  have g := one_sided lip (show SameInterval q p from ⟨h.1.symm,h.2.symm⟩) B A
  dsimp only at g ⊢
  rw [←h.1,←h.2,timesComm q.stock p.stock,timesComm B.S A.S,
      comm (B.h*p.stock), timesSub] at g
  rw [timesSub,←diff (_*_) (_*_)]
  exact negOrder g

#print axioms one_sided
#print axioms both
end ArbitraryTag
