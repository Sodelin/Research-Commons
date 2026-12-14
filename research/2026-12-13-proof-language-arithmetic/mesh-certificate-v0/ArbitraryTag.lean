import CoordinateStocks
set_option autoImplicit false
namespace ArbitraryTag
open CoordinateStocks ModulusZone OverlayGeometry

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
    | zero => simp [roll]
    | succ n ih =>
      rw [roll,ih,roll]
      simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
      omega
  simpa only [WindowGeometry.score,p.first,p.final] using aux p.last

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
    have i1 := Int.mul_le_mul_of_nonneg_right (A.inside i hi).1 (Int.le_of_lt q.stockPos)
    have i2 := Int.mul_le_mul_of_nonneg_right (A.inside i hi).2 (Int.le_of_lt q.stockPos)
    have j1 := Int.mul_le_mul_of_nonneg_right (B.inside j hj).1 (Int.le_of_lt p.stockPos)
    have j2 := Int.mul_le_mul_of_nonneg_right (B.inside j hj).2 (Int.le_of_lt p.stockPos)
    have mi := Int.mul_le_mul_of_nonneg_right (A.mesh i hi) (Int.le_of_lt q.stockPos)
    have mj := Int.mul_le_mul_of_nonneg_right (B.mesh j hj) (Int.le_of_lt p.stockPos)
    rw [Int.sub_mul] at mi mj
    have z := lip _ _ _ _ (A.valid i hi) (B.valid j hj) H
      (by dsimp only [H]; omega) (by dsimp only [H]; omega)
    change D*(A.val i*B.S-B.val j*A.S)≤E at z
    rw [Int.mul_sub,Int.mul_comm (A.val i),Int.mul_comm (B.val j),← Int.mul_assoc,← Int.mul_assoc] at z
    omega
  rw [affine,affine,scale_score,scale_score_other,Int.mul_zero,Int.add_zero] at main
  dsimp only [D,H,E] at main ⊢
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc] at main ⊢
  omega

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
  rw [←h.1,←h.2,Int.mul_comm q.stock p.stock,Int.mul_comm B.S A.S,
      Int.add_comm (B.h*p.stock), Int.mul_sub] at g
  rw [Int.mul_sub]
  omega

#print axioms one_sided
#print axioms both
end ArbitraryTag
