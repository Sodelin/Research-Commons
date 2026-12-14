import TableSupply
import SignedOrderCore
set_option autoImplicit false
namespace UnitCauchy
open TableSupply CoordinateStocks PairArithmetic SignedOrderCore

private theorem ltRight {a b x : Int} (hp : 0<x) (h : a<b) : a*x<b*x := by
  rw [timesComm _ x,timesComm _ x]
  exact ltScale hp h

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

private theorem negStrict {a b : Int} (p : a<b) : -b < -a := by
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact (gap _ _).mp p

-- Uniform error for independently chosen unit-grid tables from the
-- relation. Ordinates retain separate stocks. The exact scaled result
-- is |scoreA/(n*A.S) - scoreB/(m*B.S)| < 1/k.
theorem uniform {G : ModulusZone.Value → ModulusZone.Value → Prop}
    {L k : Int} (rate : ArbitraryTag.Lip G L) (hk : 0<k)
    (n m : Nat) (hn : 0<n) (hm : 0<m)
    (fineN : 2*k*L<Int.ofNat n) (fineM : 2*k*L<Int.ofNat m)
    (A : ArbitraryTag.Table G (unitGrid n hn)) (B : ArbitraryTag.Table G (unitGrid m hm))
    (a : A.h=1) (b : B.h=1) :
    let x := CoordinateStocks.score (unitGrid n hn) A.val * (Int.ofNat m*B.S);
    let y := CoordinateStocks.score (unitGrid m hm) B.val * (Int.ofNat n*A.S);
    let stock := (Int.ofNat n*Int.ofNat m)*(A.S*B.S);
    -stock < k*(x-y) ∧ k*(x-y) < stock := by
  let N := Int.ofNat n
  let J := Int.ofNat m
  have pn : 0<N := (unitGrid n hn).stockPos
  have pm : 0<J := (unitGrid m hm).stockPos
  let p := unitGrid n hn
  let q := unitGrid m hm
  have same : SameInterval p q := by
    change 0*J=0*N ∧ N*J=J*N
    rw [zeroTimes,zeroTimes,timesComm N J]
    exact ⟨rfl,rfl⟩
  have bound := ArbitraryTag.both rate same A B
  dsimp only at bound
  change -((N*J-0*J)*((A.S*B.S)*(L*(A.h*J+B.h*N)))) ≤
      (N*J)*(B.S*(CoordinateStocks.score p A.val*J)-A.S*(CoordinateStocks.score q B.val*N)) ∧
    (N*J)*(B.S*(CoordinateStocks.score p A.val*J)-A.S*(CoordinateStocks.score q B.val*N)) ≤
      (N*J-0*J)*((A.S*B.S)*(L*(A.h*J+B.h*N))) at bound
  rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,a,b,Int.one_mul,Int.one_mul] at bound
  have unitWidth : 0<N*J := mulPos pn pm
  have core : k*L*(J+N)<N*J := by
    have hn' := ltRight pm fineN
    have hm' := ltRight pn fineM
    rw [timesComm J N] at hm'
    have twice (x : Int) : (2*k*L)*x=(k*L*x)+(k*L*x) := by
      rw [show (2:Int)=1+1 by rfl,distributeLeft,Int.one_mul,distributeLeft,distributeLeft]
    rw [twice] at hn' hm'
    change k*L*J+k*L*J<N*J at hn'
    rw [distribute]
    exact average hn' hm'
  let Bnd := (A.S*B.S)*(L*(J+N))
  let gap := B.S*(CoordinateStocks.score p A.val*J)-A.S*(CoordinateStocks.score q B.val*N)
  have upper : gap≤Bnd := unscale unitWidth bound.2
  have hneg : (N*J)*(-Bnd)≤(N*J)*gap := by rw [timesNeg]; exact bound.1
  have lower : -Bnd≤gap := unscale unitWidth hneg
  have e : k*Bnd<(N*J)*(A.S*B.S) := by
    have t := ltRight (mulPos A.pos B.pos) core
    simpa only [Bnd,slide,timesComm,switch] using t
  have l := scale hk lower
  have u := scale hk upper
  rw [timesNeg] at l
  have c : -((N*J)*(A.S*B.S)) < k*gap ∧ k*gap < (N*J)*(A.S*B.S) :=
    ⟨tri (show -((N*J)*(A.S*B.S))+1 ≤ -(k*Bnd) from negStrict e) l,weakStrict u e⟩
  simpa only [gap,p,q,N,J,slide,timesComm,switch] using c

#print axioms uniform
end UnitCauchy
