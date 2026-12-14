
namespace BernsteinGuard

theorem two_pow_add (i j : Nat) : (2:Int)^(i+j)=(2:Int)^i*(2:Int)^j := by
  induction j with
  | zero => simp only [Nat.add_zero,Int.pow_zero,Int.mul_one]
  | succ j ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ,ih,Int.mul_assoc]

def band (n : Nat) (a : Nat → Int) (L U : Int) : Prop :=
  ∀ i, i≤n → L≤a i ∧ a i≤U

theorem midpoint_left_band (n : Nat) (a : Nat → Int) (L U : Int)
    (h : band n a L U) :
    band n (leftMid n a) ((2:Int)^n*L) ((2:Int)^n*U) := by
  intro i hi
  obtain ⟨l,u⟩ := coefficient_band 1 1 i a L U (by decide) (by decide)
    (fun k hk => h k (by omega))
  change (2:Int)^i*L≤fold 1 1 i a at l
  change fold 1 1 i a≤(2:Int)^i*U at u
  have p : 0≤(2:Int)^(n-i) := Int.le_of_lt (Int.pow_pos (show (0:Int)<2 by decide))
  have e : (2:Int)^(n-i)*(2:Int)^i=(2:Int)^n := by
    rw [←two_pow_add,show n-i+i=n by omega]
  have lo := Int.mul_le_mul_of_nonneg_left l p
  have up := Int.mul_le_mul_of_nonneg_left u p
  rw [←Int.mul_assoc,e] at lo
  rw [←Int.mul_assoc,e] at up
  exact ⟨lo,up⟩

theorem midpoint_right_band (n : Nat) (a : Nat → Int) (L U : Int)
    (h : band n a L U) :
    band n (rightMid n a) ((2:Int)^n*L) ((2:Int)^n*U) := by
  intro i hi
  obtain ⟨l,u⟩ := coefficient_band 1 1 (n-i) (fun k => a (i+k)) L U (by decide) (by decide)
    (fun k hk => h (i+k) (by omega))
  change (2:Int)^(n-i)*L≤fold 1 1 (n-i) (fun k => a (i+k)) at l
  change fold 1 1 (n-i) (fun k => a (i+k))≤(2:Int)^(n-i)*U at u
  have p : 0≤(2:Int)^i := Int.le_of_lt (Int.pow_pos (show (0:Int)<2 by decide))
  have e : (2:Int)^i*(2:Int)^(n-i)=(2:Int)^n := by
    rw [←two_pow_add,show i+(n-i)=n by omega]
  have lo := Int.mul_le_mul_of_nonneg_left l p
  have up := Int.mul_le_mul_of_nonneg_left u p
  rw [←Int.mul_assoc,e] at lo
  rw [←Int.mul_assoc,e] at up
  exact ⟨lo,up⟩

def refineMid (n : Nat) (a : Nat → Int) : List Bool → Nat → Int
  | [] => a
  | false :: path => refineMid n (leftMid n a) path
  | true :: path => refineMid n (rightMid n a) path

def inflation (n : Nat) (path : List Bool) : Int :=
  (2:Int)^(n*path.length)

theorem refine_band (n : Nat) (a : Nat → Int) (L U : Int) (path : List Bool)
    (h : band n a L U) :
    band n (refineMid n a path) (inflation n path*L) (inflation n path*U) := by
  induction path generalizing a L U with
  | nil => simpa only [refineMid,inflation,List.length_nil,Nat.mul_zero,Int.pow_zero,Int.one_mul] using h
  | cons b path ih =>
    have eq (z : Int) : inflation n path*((2:Int)^n*z)=inflation n (b::path)*z := by
      unfold inflation
      rw [←Int.mul_assoc,←two_pow_add,List.length_cons,Nat.mul_add,Nat.mul_one]
    cases b with
    | false =>
      simp only [refineMid]
      simpa only [eq] using ih (leftMid n a) ((2:Int)^n*L) ((2:Int)^n*U) (midpoint_left_band n a L U h)
    | true =>
      simp only [refineMid]
      simpa only [eq] using ih (rightMid n a) ((2:Int)^n*L) ((2:Int)^n*U) (midpoint_right_band n a L U h)

theorem positive_guard (x y : Int) (n : Nat) (a : Nat → Int) (L U : Int)
    (hx : 0≤x) (hy : 0≤y) (dpos : 0<x+y) (lpos : 0<L)
    (cert : band n (toControls n a) L U) :
    0<homo x y n a := by
  have le := (converted_gap x y n a L U hx hy cert).1
  have bpos := Int.mul_pos (Int.pow_pos (m:=n) dpos) lpos
  have hp := Int.lt_of_lt_of_le bpos le
  by_cases hh : 0<homo x y n a
  · exact hh
  · have hh' : homo x y n a≤0 := by omega
    have opp := Int.mul_le_mul_of_nonneg_left hh' (Int.le_of_lt (scale_pos n))
    rw [Int.mul_zero] at opp
    omega

theorem negative_guard (x y : Int) (n : Nat) (a : Nat → Int) (L U : Int)
    (hx : 0≤x) (hy : 0≤y) (dpos : 0<x+y) (upos : U<0)
    (cert : band n (toControls n a) L U) :
    homo x y n a<0 := by
  have le := (converted_gap x y n a L U hx hy cert).2
  have bneg := Int.mul_neg_of_pos_of_neg (Int.pow_pos (m:=n) dpos) upos
  have hp := Int.lt_of_le_of_lt le bneg
  by_cases hh : homo x y n a<0
  · exact hh
  · have hh' : 0≤homo x y n a := by omega
    have opp := Int.mul_nonneg (Int.le_of_lt (scale_pos n)) hh'
    omega

-- Generic cleared comparison for guarded denominators on the two sample points.
theorem guarded_pair_compare (x y u v : Int) (n : Nat) (a : Nat → Int) (L U P R : Int)
    (hx : 0≤x) (hy : 0≤y) (hu : 0≤u) (hv : 0≤v)
    (d₁ : 0<x+y) (d₂ : 0<u+v)
    (cert : band n (toControls n a) L U) (sign : 0<L ∨ U<0) :
    P≤R ↔ (homo x y n a*homo u v n a)*P≤(homo x y n a*homo u v n a)*R := by
  have hpos : 0<homo x y n a*homo u v n a := by
    cases sign with
    | inl p =>
      exact Int.mul_pos (positive_guard x y n a L U hx hy d₁ p cert)
        (positive_guard u v n a L U hu hv d₂ p cert)
    | inr p =>
      exact Int.mul_pos_of_neg_of_neg (negative_guard x y n a L U hx hy d₁ p cert)
        (negative_guard u v n a L U hu hv d₂ p cert)
  constructor
  · intro h
    exact Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hpos)
  · intro h
    by_cases rr : P≤R
    · exact rr
    · have lt : R<P := by omega
      have z := Int.mul_lt_mul_of_pos_left lt hpos
      omega


def pullPath : List Bool → Int → Int → Int × Int
  | [], x, y => (x,y)
  | b::rest, x, y =>
    let z := pullPath rest x y
    if b then (2*z.1+z.2,z.2) else (z.1,z.1+2*z.2)

theorem refine_evaluator (n : Nat) (a : Nat → Int) (path : List Bool) (x y : Int) :
    fold x y n (refineMid n a path) =
      fold (pullPath path x y).1 (pullPath path x y).2 n a := by
  induction path generalizing a with
  | nil => rfl
  | cons b tail ih =>
    cases b with
    | false =>
      change fold x y n (refineMid n (leftMid n a) tail)=
        fold (pullPath tail x y).1 ((pullPath tail x y).1+2*(pullPath tail x y).2) n a
      rw [ih,midpoint_left]
    | true =>
      change fold x y n (refineMid n (rightMid n a) tail)=
        fold (2*(pullPath tail x y).1+(pullPath tail x y).2) (pullPath tail x y).2 n a
      rw [ih,midpoint_right]

theorem pull_nonnegative (path : List Bool) (x y : Int) (hx : 0≤x) (hy : 0≤y)
    (h : 0<x+y) :
    0≤(pullPath path x y).1 ∧ 0≤(pullPath path x y).2 ∧
      0<(pullPath path x y).1+(pullPath path x y).2 := by
  induction path with
  | nil => exact ⟨hx,hy,h⟩
  | cons b tail ih =>
    obtain ⟨a,b',c⟩ := ih
    cases b <;> simp only [pullPath,Bool.false_eq_true,if_false,if_true] <;>
      (refine ⟨?_,?_,?_⟩ <;> omega)

theorem descendant_quotient_compare (n : Nat) (a : Nat → Int) (L U P R x y u v : Int)
    (p q : List Bool)
    (xy : 0≤x ∧ 0≤y ∧ 0<x+y) (uv : 0≤u ∧ 0≤v ∧ 0<u+v)
    (cert : band n (toControls n a) L U) (sign : 0<L ∨ U<0) :
    let s := pullPath p x y
    let t := pullPath q u v
    P≤R ↔ (homo s.1 s.2 n a*homo t.1 t.2 n a)*P≤
      (homo s.1 s.2 n a*homo t.1 t.2 n a)*R := by
  obtain ⟨x₁,x₂,x₃⟩ := pull_nonnegative p x y xy.1 xy.2.1 xy.2.2
  obtain ⟨u₁,u₂,u₃⟩ := pull_nonnegative q u v uv.1 uv.2.1 uv.2.2
  exact guarded_pair_compare _ _ _ _ n a L U P R x₁ x₂ u₁ u₂ x₃ u₃ cert sign

#print axioms refine_evaluator
#print axioms descendant_quotient_compare
#print axioms refine_band
#print axioms guarded_pair_compare
end BernsteinGuard

