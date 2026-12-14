import QuadraticNames
set_option autoImplicit false
namespace QuadraticNames

def times (F : Family) (w : Int) : Family :=
  fun n y R => ∃ x, F n x R ∧ y=w*x

theorem scale_lower (F : Family) (w a b : Int) :
    lower (times F w) a b ↔ lower F a (b*w) := by
  constructor
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
    simpa only [Int.mul_assoc] using h n (w*x) R hn ⟨x,hx,rfl⟩
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n y R hn hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := hy
    simpa only [Int.mul_assoc] using h n x R hn hx

theorem scale_upper (F : Family) (w a b : Int) :
    upper (times F w) a b ↔ upper F a (b*w) := by
  constructor
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
    simpa only [Int.mul_assoc] using h n (w*x) R hn ⟨x,hx,rfl⟩
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n y R hn hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := hy
    simpa only [Int.mul_assoc] using h n x R hn hx

theorem negative_lower (F : Family) (w a b : Int) :
    lower (times F (-w)) a b ↔ upper F (-a) (b*w) := by
  rw [scale_lower]
  unfold lower upper
  simp only [Int.mul_neg,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm]

theorem negative_upper (F : Family) (w a b : Int) :
    upper (times F (-w)) a b ↔ lower F (-a) (b*w) := by
  rw [scale_upper]
  unfold lower upper
  simp only [Int.mul_neg,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_neg,Int.add_comm]

def positiveStock (F : Family) := ∀ n x R, F n x R → 0<R
def arbitrarilyFine (F : Family) := ∀ k : Nat, ∃ n x R, k≤n ∧ F n x R

theorem zero_tests (F : Family) (hs : positiveStock F) (ha : arbitrarilyFine F) (a b : Int) :
    (lower (times F 0) a b ↔ a<0) ∧ (upper (times F 0) a b ↔ 0<a) := by
  constructor
  · rw [scale_lower]
    constructor
    · rintro ⟨k,m,hm,h⟩
      obtain ⟨n,x,R,hk,hr⟩ := ha k
      have H := h n x R hk hr
      have hp := hs n x R hr
      by_cases hn : 0≤a
      · have e := Int.mul_nonneg hn (Int.le_of_lt hp)
        have e' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (show -(a*R)≤0 by omega)
        simp only [Int.mul_zero,Int.zero_mul,Int.zero_sub] at H
        omega
      · omega
    · intro hn
      refine ⟨0,1,by decide,fun n x R _ hr => ?_⟩
      have e := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤ -a by omega) (Int.le_of_lt (hs n x R hr))
      simpa only [Int.mul_one,Int.one_mul,Int.neg_mul,Int.mul_zero,Int.zero_mul,Int.zero_sub] using e
  · rw [scale_upper]
    constructor
    · rintro ⟨k,m,hm,h⟩
      obtain ⟨n,x,R,hk,hr⟩ := ha k
      have H := h n x R hk hr
      have hp := hs n x R hr
      by_cases hn : a≤0
      · have e := Int.mul_nonpos_of_nonpos_of_nonneg hn (Int.le_of_lt hp)
        have e' := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) e
        simp only [Int.mul_zero,Int.zero_mul,Int.sub_zero] at H
        omega
      · omega
    · intro hn
      refine ⟨0,1,by decide,fun n x R _ hr => ?_⟩
      have e := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤a by omega) (Int.le_of_lt (hs n x R hr))
      simpa only [Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul,Int.sub_zero] using e

#print axioms scale_lower
#print axioms negative_lower
#print axioms negative_upper
#print axioms zero_tests
end QuadraticNames
