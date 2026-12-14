import HalfTurn
set_option autoImplicit false
namespace TurnScale
open QuadraticNames Diamond Slit

theorem positiveSum (f : Nat → Int) (n : Nat) (hn : 0<n)
    (h : ∀ i, i<n → 0<f i) : 0<DirectContourSums.total f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [DirectContourSums.total]
    have t := h n (by omega)
    cases n with
    | zero => rw [DirectContourSums.total,Int.zero_add]; exact t
    | succ j => exact Int.add_pos (ih (by omega) (fun i hi => h i (by omega))) t

theorem positive {D x R : Int} {n : Nat} (hd : 0<D)
    (p : FullFamily D n x R) : 0<x ∧ 0<R := by
  obtain ⟨hn,hr,h,rfl⟩ := p
  refine ⟨?_,hr⟩
  rw [period_four]
  apply Int.mul_pos (by decide)
  change 0 < DirectContourSums.total (fun i => (reading D R n i).2) n
  apply positiveSum _ _ hn
  intro i hi
  have e := (components hd h hi).2
  have t : 0 < (n:Int) := by omega
  have u := TriangleResidual.square (ord n i)
  apply Int.lt_of_mul_lt_mul_left (a:=QuarterArcBridge.den n (ord n i))
  · rw [Int.mul_zero,e]
    exact Int.mul_pos (Int.mul_pos (by decide) hr) t
  · exact Int.le_of_lt (Int.add_pos_of_pos_of_nonneg (Int.mul_pos t t) u)

def power (F : Family) (k : Nat) : Family :=
  fun n u V => ∃ x R, F n x R ∧ u=x^k ∧ V=R^k

def changeUnit (F : Family) (a d : Int) : Family :=
  fun n y S => ∃ x R, F n x R ∧ y=a*x ∧ S=d*R

theorem names {F : Family} (hp : positiveStock F) (a d p q : Int) (hd : 0<d) :
    (lower (changeUnit F a d) p q ↔ lower F (p*d) (q*a)) ∧
    (upper (changeUnit F a d) p q ↔ upper F (p*d) (q*a)) := by
  have inc {R : Int} (hr : 0<R) : R ≤ d*R := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1≤d by omega) (Int.le_of_lt hr)
    rwa [Int.one_mul] at h
  constructor <;> constructor
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
    simpa only [Int.mul_assoc] using Int.le_trans (inc (hp _ _ _ hx))
      (h n _ _ hn ⟨x,R,hx,rfl,rfl⟩)
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,d*m,Int.mul_pos hd hm,?_⟩
    rintro n _ _ hn ⟨x,R,hx,rfl,rfl⟩
    simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_left (h n x R hn hx) (Int.le_of_lt hd)
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
    simpa only [Int.mul_assoc] using Int.le_trans (inc (hp _ _ _ hx))
      (h n _ _ hn ⟨x,R,hx,rfl,rfl⟩)
  · rintro ⟨k,m,hm,h⟩
    refine ⟨k,d*m,Int.mul_pos hd hm,?_⟩
    rintro n _ _ hn ⟨x,R,hx,rfl,rfl⟩
    simpa only [Int.mul_assoc] using Int.mul_le_mul_of_nonneg_left (h n x R hn hx) (Int.le_of_lt hd)

theorem powerNames (D a d p q : Int) (k : Nat) (hd : 0<d) :
    let F := power (FullFamily D) k
    (lower (changeUnit F a d) p q ↔ lower F (p*d) (q*a)) ∧
    (upper (changeUnit F a d) p q ↔ upper F (p*d) (q*a)) := by
  refine names ?_ _ _ _ _ hd
  rintro n _ _ ⟨x,R,h,rfl,rfl⟩
  exact Int.pow_pos h.2.1

theorem productPower (a x : Int) (k : Nat) : (a*x)^k=a^k*x^k := by
  induction k with
  | zero => simp only [Int.pow_zero,Int.one_mul]
  | succ k h =>
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ,h]
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem transport {D x R : Int} {n : Nat} (hd : 0<D)
    (p : FullFamily D n x R) (a d : Int) (h : 0<d) (k : Nat) :
    0<d*R^k ∧ 0<(d*R^k)*x^k ∧
    (a*x^k)*R^k*d=a*((d*R^k)*x^k) ∧
    (a*x)^k*(d^k*R^k)=(a^k*x^k)*(d*R)^k := by
  obtain ⟨hx,hr⟩ := positive hd p
  have s := Int.mul_pos h (Int.pow_pos (m:=k) hr)
  refine ⟨s,Int.mul_pos s (Int.pow_pos hx),?_,?_⟩
  · simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  · rw [productPower, productPower d R]

-- Radius r expressed in length ticks: the one-turn length reading is r*x/R.
-- Dividing by the same r cancels it at every degree.
theorem radius {D x R : Int} {n : Nat} (hd : 0<D)
    (p : FullFamily D n x R) (a d r : Int) (h : 0<d) (hr : 0<r) (k : Nat) :
    0<d*R^k*r^k ∧
    (a*(r*x)^k)*(d*R^k)=(a*x^k)*(d*R^k*r^k) ∧
    changeUnit (power (FullFamily D) k) a d n (a*x^k) (d*R^k) := by
  refine ⟨Int.mul_pos (transport hd p a d h k).1 (Int.pow_pos hr),?_,x^k,R^k,
    ⟨x,R,p,rfl,rfl⟩,rfl,rfl⟩
  rw [productPower]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem halfNames (D p q : Int) :
    (lower (changeUnit (FullFamily D) 1 2) p q ↔ lower (HalfFamily D) p q) ∧
    (upper (changeUnit (FullFamily D) 1 2) p q ↔ upper (HalfFamily D) p q) := by
  have s : positiveStock (FullFamily D) := fun _ _ _ h => h.2.1
  have e := names s 1 2 p q (by decide)
  rw [Int.mul_one] at e
  have t := turn_names D (p*2) q
  have f : positiveStock (HalfFamily D) := fun _ _ _ h => h.2.1
  have g := names f 2 2 p q (by decide)
  rw [Int.mul_comm q 2] at g
  have idL : lower (changeUnit (HalfFamily D) 2 2) p q ↔ lower (HalfFamily D) p q := by
    constructor
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
      have w := h n _ _ hn ⟨x,R,hx,rfl,rfl⟩
      simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_sub] at w ⊢
      omega
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,?_⟩
      rintro n _ _ hn ⟨x,R,hx,rfl,rfl⟩
      have w := h n x R hn hx
      simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_sub] at w ⊢
      omega
  have idU : upper (changeUnit (HalfFamily D) 2 2) p q ↔ upper (HalfFamily D) p q := by
    constructor
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
      have w := h n _ _ hn ⟨x,R,hx,rfl,rfl⟩
      simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_sub] at w ⊢
      omega
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,?_⟩
      rintro n _ _ hn ⟨x,R,hx,rfl,rfl⟩
      have w := h n x R hn hx
      simp only [show (2:Int)=1+1 by rfl,Int.add_mul,Int.one_mul,Int.mul_add,Int.mul_sub] at w ⊢
      omega
  exact ⟨e.1.trans (t.1.trans (g.1.symm.trans idL)), e.2.trans (t.2.trans (g.2.symm.trans idU))⟩

#print axioms radius
#print axioms halfNames
#print axioms positive
#print axioms powerNames
#print axioms transport
end TurnScale
