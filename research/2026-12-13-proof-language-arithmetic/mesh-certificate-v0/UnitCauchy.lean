import TableSupply
set_option autoImplicit false
namespace UnitCauchy
open TableSupply CoordinateStocks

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
  have pn : 0<N := Int.ofNat_lt.mpr hn
  have pm : 0<J := Int.ofNat_lt.mpr hm
  let p := unitGrid n hn
  let q := unitGrid m hm
  have same : SameInterval p q := by
    change 0*J=0*N ∧ N*J=J*N
    rw [Int.zero_mul,Int.zero_mul,Int.mul_comm N J]
    exact ⟨rfl,rfl⟩
  have bound := ArbitraryTag.both rate same A B
  dsimp only at bound
  change -((N*J-0*J)*((A.S*B.S)*(L*(A.h*J+B.h*N)))) ≤
      (N*J)*(B.S*(CoordinateStocks.score p A.val*J)-A.S*(CoordinateStocks.score q B.val*N)) ∧
    (N*J)*(B.S*(CoordinateStocks.score p A.val*J)-A.S*(CoordinateStocks.score q B.val*N)) ≤
      (N*J-0*J)*((A.S*B.S)*(L*(A.h*J+B.h*N))) at bound
  rw [Int.zero_mul,Int.sub_zero,a,b,Int.one_mul,Int.one_mul] at bound
  have unitWidth : 0<N*J := Int.mul_pos pn pm
  have core : k*L*(J+N)<N*J := by
    have hn' := Int.mul_lt_mul_of_pos_right fineN pm
    have hm' := Int.mul_lt_mul_of_pos_right fineM pn
    rw [Int.mul_comm J N] at hm'
    have twice (x : Int) : (2*k*L)*x=(k*L*x)+(k*L*x) := by
      rw [show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.add_mul,Int.add_mul]
    rw [twice] at hn' hm'
    change k*L*J+k*L*J<N*J at hn'
    rw [Int.mul_add]
    omega
  let Bnd := (A.S*B.S)*(L*(J+N))
  let gap := B.S*(CoordinateStocks.score p A.val*J)-A.S*(CoordinateStocks.score q B.val*N)
  have upper : gap≤Bnd := Int.le_of_mul_le_mul_left bound.2 unitWidth
  have hneg : (N*J)*(-Bnd)≤(N*J)*gap := by rw [Int.mul_neg]; exact bound.1
  have lower : -Bnd≤gap := Int.le_of_mul_le_mul_left hneg unitWidth
  have e : k*Bnd<(N*J)*(A.S*B.S) := by
    have t := Int.mul_lt_mul_of_pos_right core (Int.mul_pos A.pos B.pos)
    simpa only [Bnd,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using t
  have l := Int.mul_le_mul_of_nonneg_left lower (Int.le_of_lt hk)
  have u := Int.mul_le_mul_of_nonneg_left upper (Int.le_of_lt hk)
  rw [Int.mul_neg] at l
  have c : -((N*J)*(A.S*B.S)) < k*gap ∧ k*gap < (N*J)*(A.S*B.S) :=
    ⟨Int.lt_of_lt_of_le (Int.neg_lt_neg e) l,Int.lt_of_le_of_lt u e⟩
  simpa only [gap,p,q,N,J,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using c

#print axioms uniform
end UnitCauchy
