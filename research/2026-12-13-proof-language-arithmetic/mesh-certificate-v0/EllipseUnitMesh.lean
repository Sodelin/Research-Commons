import ScaledEnvelope
set_option autoImplicit false
namespace IntervalOverlap
namespace PairGrid

theorem envelope_raise (y f : Nat → Int) (n : Nat) :
    envelopeTotal y n (fun i => f i+1)=envelopeTotal y n f+(y n-y 0) := by
  unfold envelopeTotal
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    simp only [tally]
    rw [ih,Int.add_mul,Int.one_mul]
    omega

-- Local lower-to-upper comparisons for any two overlapping cells
-- imply a normalized comparison of the two full lower perimeter totals.
-- The extra terms are exactly the independent rounding ticks.
theorem unit_mesh (p : PairGrid) (lx ly : Nat → Int) (R S K : Int)
    (x0 : p.x 0=0) (xn : p.x p.n=p.d)
    (y0 : p.y 0=0) (ym : p.y p.m=p.e)
    (test : ∀ i, i<p.n → ∀ j, j<p.m → 0<p.width i j →
      (p.d*p.e)*(S*lx i-R*(ly j+1))≤K ∧
      (p.d*p.e)*(R*ly j-S*(lx i+1))≤K) :
    let W := p.e*S*envelopeTotal p.x p.n lx-p.d*R*envelopeTotal p.y p.m ly;
    W≤K+p.d*R*p.e := by
  obtain ⟨lo,_⟩ := p.brackets lx (fun i => lx i+1) ly (fun j => ly j+1) R S (p.d*p.e) (fun _ _ => K) test
  rw [flat] at lo
  simp only [diff, X, x0,xn,Int.mul_zero,Int.sub_zero] at lo
  rw [Int.mul_comm K,Int.mul_comm p.e p.d] at lo
  have t := Int.le_of_mul_le_mul_left lo (Int.mul_pos p.hd p.he)
  rw [envelope_raise,ym,y0,Int.sub_zero,Int.mul_add] at t
  dsimp only
  omega

theorem unit_mesh_two (p : PairGrid) (lx ly : Nat → Int) (R S K : Int)
    (x0 : p.x 0=0) (xn : p.x p.n=p.d)
    (y0 : p.y 0=0) (ym : p.y p.m=p.e)
    (test : ∀ i, i<p.n → ∀ j, j<p.m → 0<p.width i j →
      (p.d*p.e)*(S*lx i-R*(ly j+1))≤K ∧
      (p.d*p.e)*(R*ly j-S*(lx i+1))≤K) :
    let W := p.e*S*envelopeTotal p.x p.n lx-p.d*R*envelopeTotal p.y p.m ly;
    -K-p.e*S*p.d≤W ∧ W≤K+p.d*R*p.e := by
  obtain ⟨_,hi⟩ := p.brackets lx (fun i => lx i+1) ly (fun j => ly j+1) R S (p.d*p.e) (fun _ _ => K) test
  rw [flat] at hi
  simp only [diff,X,x0,xn,Int.mul_zero,Int.sub_zero] at hi
  rw [Int.mul_comm K,Int.mul_comm p.e p.d,←Int.mul_neg] at hi
  have t := Int.le_of_mul_le_mul_left hi (Int.mul_pos p.hd p.he)
  rw [envelope_raise,xn,x0,Int.sub_zero,Int.mul_add] at t
  exact ⟨by omega,p.unit_mesh lx ly R S K x0 xn y0 ym test⟩

#print axioms unit_mesh_two
end PairGrid
end IntervalOverlap
