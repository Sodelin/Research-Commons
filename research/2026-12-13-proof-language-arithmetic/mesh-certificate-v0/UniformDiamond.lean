import Diamond
set_option autoImplicit false
namespace UniformDiamond
open GaussianCleared TriangleResidual Polygon Slit

def p (n i : Nat) : G := (n, Diamond.ord n i)
def fund (n : Nat) := product (fun i => normSq (p n i)) n

def receipt (n i : Nat) : G :=
  mul (mul (fund n / normSq (p n i),0) (0,2)) (conj (p n i))

theorem size (n i : Nat) : Clear n (p n i) := by
  unfold Clear normSq p
  dsimp only
  have := nonneg (0,Diamond.ord n i)
  simp only [normSq,Int.zero_mul,Int.zero_add] at this
  omega

theorem positive {n : Nat} (hn : 0<n) : 0<fund n :=
  product_pos _ _ (fun i => Int.lt_of_lt_of_le (Int.mul_pos (by omega) (by omega)) (size n i))

theorem paid (x h : G) (R : Int) :
    TriangleResidual.pay (normSq x*(R/normSq x)) x h (mul (mul (R/normSq x,0) h) (conj x)) := by
  unfold TriangleResidual.pay
  rw [assoc,comm (conj _),inv_exact,comm _ (normSq x,0),←assoc]
  simp only [mul,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero]

theorem transform {n i : Nat} (hi : i<n) (w : G) (hw : 1≤normSq w) :
    Clear n (mul (p n i) w) ∧ TriangleResidual.pay (fund n) (mul (p n i) w) (mul (0,2) w) (receipt n i) := by
  have h := paid (p n i) (0,2) (fund n)
  rw [Int.mul_ediv_cancel' (show normSq (p n i) ∣ fund n from factor (fun j => normSq (p n j)) n i hi)] at h
  constructor
  · unfold Clear
    rw [norm_mul]
    have k := Int.mul_le_mul_of_nonneg_left hw (nonneg (p n i))
    rw [Int.mul_one] at k
    exact Int.le_trans (size n i) k
  · unfold TriangleResidual.pay
    rw [←assoc,←assoc (fund n,0),show mul (receipt n i) (p n i)=_ from h]

theorem mid (D : Int) (n i : Nat) :
    z n i (sc D E) (sc D N) = mul (p n i) (D,D) := by
  apply Prod.ext <;> simp only [show (2:Int)=1+1 by rfl,z,sc,E,N,add,mul,p,Diamond.ord,Int.mul_zero,Int.mul_one,
      Int.add_zero,Int.zero_add,Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

theorem disp (D : Int) : twice (sub (sc D N) (sc D E)) = mul (0,2) (D,D) := by
  apply Prod.ext <;> simp only [twice,add,sub,sc,E,N,mul,Int.mul_zero,Int.zero_mul,Int.mul_one] <;> omega

theorem uniform (n : Nat) (hn : 0<n) :
    0<fund n ∧ ∀ D : Int, 0<D → ∀ i, i<n →
      Clear n (z n i (sc D E) (sc D N)) ∧
      TriangleResidual.pay (fund n) (z n i (sc D E) (sc D N)) (twice (sub (sc D N) (sc D E))) (receipt n i) := by
  refine ⟨positive hn,?_⟩
  intro D hd i hi
  rw [mid,disp]
  exact transform hi _ (by simp only [normSq];have := Int.mul_pos hd hd;omega)

theorem literal_iff {n : Nat} {D R : Int} (hd : 0<D) :
    Realized D R n E N ↔ ∀ i, i<n → normSq (z n i (sc D E) (sc D N)) ∣ R := by
  constructor
  · intro h i hi
    let x := z n i (sc D E) (sc D N)
    let y := twice (sub (sc D N) (sc D E))
    have u := paid x y R
    have v := (h i hi).2
    have e : mul (R,0) y = mul (normSq x*(R/normSq x),0) y := Eq.trans (Eq.symm v) u
    have a := congrArg Prod.snd e
    simp only [mul,Int.zero_mul,Int.add_zero] at a
    exact ⟨R/normSq x,Int.eq_of_mul_eq_mul_right (show y.2≠0 by
      simp only [y,twice,sub,sc,N,E,add,Int.mul_one,Int.mul_zero];omega) a⟩
  · intro h i hi
    have u := paid (z n i (sc D E) (sc D N)) (twice (sub (sc D N) (sc D E))) R
    rw [Int.mul_ediv_cancel' (h i hi)] at u
    exact ⟨(uniform n (by omega)).2 D hd i hi |>.1,u⟩

theorem obstruction {n : Nat} (hn : 0<n) {R D : Int} (hr : 0<R) (hd : R≤D) :
    ¬ Realized D R n E N := by
  intro h
  have v := (literal_iff (by omega : 0<D)).mp h 0 hn
  rw [mid,norm_mul] at v
  have l : 1≤normSq (p n 0) := Int.lt_of_lt_of_le
    (Int.mul_pos (by omega) (by omega)) (size n 0)
  have j := Int.mul_le_mul_of_nonneg_right l (nonneg (D,D))
  rw [Int.one_mul] at j
  have k := Int.mul_le_mul_of_nonneg_left (show 1≤D by omega) (show 0≤D by omega)
  rw [Int.mul_one] at k
  have q : R<normSq (D,D) := by simp only [normSq];omega
  exact (Int.ne_of_gt hr) (Int.eq_zero_of_ediv_eq_zero v
    (Int.ediv_eq_zero_of_lt (by omega) (Int.lt_of_lt_of_le q j)))

theorem regression : fund 1=1 ∧ receipt 1 0=(0,2) ∧ Diamond.reading 37 1 1 0=(0,0) := by decide

#print axioms uniform
#print axioms literal_iff
#print axioms obstruction
#print axioms regression
end UniformDiamond
