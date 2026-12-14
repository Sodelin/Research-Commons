import TriangleEdgeOrientation
set_option autoImplicit false
namespace TriangleResidual
open GaussianCleared
def stretch (D : Int) (a : G) : G := (D*a.1,D*a.2)

theorem pay_stretch_iff {D R : Int} {a b u : G} (hD : D ≠ 0) :
    edgePay R (stretch D a) (stretch D b) u ↔ edgePay R a b u := by
  have H (x y : G) : mul x (stretch D y) = stretch D (mul x y) := by
    apply Prod.ext <;> simp only [mul,stretch,Int.mul_sub,Int.mul_add,
      Int.mul_assoc,Int.mul_left_comm]
  have m : add (stretch D a) (stretch D b) = stretch D (add a b) := by
    apply Prod.ext <;> simp [add,stretch,Int.mul_add]
  have d : twice (sub (stretch D b) (stretch D a)) = stretch D (twice (sub b a)) := by
    apply Prod.ext <;> simp [twice,sub,add,stretch,Int.mul_add,Int.mul_sub]
  unfold edgePay pay
  rw [m,d,H,H]
  constructor
  · intro heq
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    apply Prod.ext
    · exact Int.eq_of_mul_eq_mul_left hD h₁
    · exact Int.eq_of_mul_eq_mul_left hD h₂
  · exact congrArg (stretch D)

theorem pay_scale_stock {a b u : G} {R : Int} (h : edgePay R a b u) (T : Int) :
    edgePay (T*R) a b (stretch T u) := by
  have H (x y : G) : mul (stretch T x) y = stretch T (mul x y) := by
    apply Prod.ext <;> simp only [mul,stretch,Int.mul_sub,Int.mul_add,Int.mul_assoc]
  have h' : mul u (add a b) = mul (R,0) (twice (sub b a)) := h
  unfold edgePay pay
  rw [H,h',←H]
  have z : stretch T (R,0) = (T*R,0) := by simp [stretch]
  rw [z]

-- Independently rescaled copies of the same edge agree exactly when their
-- integer receipts are interpreted in the respective stocks.
theorem shared_edge_cross {a b u v : G} {D E R S : Int}
    (hD : D ≠ 0) (hE : E ≠ 0) (nz : 0 < normSq (add a b))
    (h : edgePay R (stretch D a) (stretch D b) u)
    (k : edgePay S (stretch E a) (stretch E b) v) :
    stretch S u = stretch R v := by
  have h₁ := pay_scale_stock ((pay_stretch_iff hD).1 h) S
  have h₂ := pay_scale_stock ((pay_stretch_iff hE).1 k) R
  rw [Int.mul_comm R S] at h₂
  exact edge_unique h₁ h₂ nz

theorem shared_edge_opposite {a b u v : G} {D E R S : Int}
    (hD : D ≠ 0) (hE : E ≠ 0) (nz : 0 < normSq (add a b))
    (h : edgePay R (stretch D a) (stretch D b) u)
    (k : edgePay S (stretch E b) (stretch E a) v) :
    stretch S u = neg (stretch R v) := by
  have hr := shared_edge_cross hD hE nz h (edge_reverse k)
  have he : stretch R (neg v) = neg (stretch R v) := by
    apply Prod.ext <;> simp [stretch,neg,Int.mul_neg]
  exact hr.trans he

open DirectContourSums

theorem total_shift (f : Nat → Int) (n : Nat) :
    total f (n+1)=f 0+total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    calc
      total f (n+1+1) = total f (n+1) + f (n+1) := rfl
      _ = f 0 + total (fun i => f (i+1)) (n+1) := by
        rw [ih]
        change f 0 + total (fun i => f (i+1)) n + f (n+1) =
          f 0 + (total (fun i => f (i+1)) n + f (n+1))
        omega

theorem total_on_window (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i<n → f i=g i) : total f n=total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun i hi => h i (by omega)), h n (by omega)]

theorem reverse_reading (f : Nat → Int) (n : Nat) :
    total (fun i => f (n-1-i)) n = total f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_shift,total]
    have he : total (fun i => f (n+1-1-(i+1))) n =
        total (fun i => f (n-1-i)) n := by
      apply total_on_window
      intro i _
      congr 1
      omega
    change f (n+1-1-0)+total (fun i => f (n+1-1-(i+1))) n=_
    rw [he,ih]
    simp [Int.add_comm]

-- The full directed-edge sums in independently chosen stocks agree with
-- the opposite orientation, given the same physical partition in reverse.
theorem shared_edge_total_opposite (n : Nat) (a b u v : Nat → G)
    {D E R S : Int} (hD : D ≠ 0) (hE : E ≠ 0)
    (nz : ∀ i, i<n → 0<normSq (add (a i) (b i)))
    (h : ∀ i, i<n → edgePay R (stretch D (a i)) (stretch D (b i)) (u i))
    (k : ∀ i, i<n → edgePay S (stretch E (b i)) (stretch E (a i)) (v (n-1-i)))
    (im : Bool) :
    total (fun i => S*part im (u i)) n = -total (fun i => R*part im (v i)) n := by
  have he : total (fun i => S*part im (u i)) n =
      total (fun i => 0-(R*part im (v (n-1-i)))) n := by
    apply total_on_window
    intro i hi
    have e := shared_edge_opposite hD hE (nz i hi) (h i hi) (k i hi)
    have e' := congrArg (part im) e
    cases im <;> simpa only [part,stretch,neg,if_true,if_false,Bool.false_eq_true,Int.zero_sub] using e'
  rw [he,total_sub,reverse_reading (fun i => R*part im (v i)) n]
  have zero (m : Nat) : total (fun _ => (0:Int)) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [total,ih]
  rw [zero n]
  omega

#print axioms shared_edge_total_opposite
#print axioms shared_edge_opposite
#print axioms pay_stretch_iff
#print axioms shared_edge_cross
end TriangleResidual
