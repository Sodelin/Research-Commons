import Lean
namespace ProofBridge.Pocket

def stepNumerator (m p l : Nat) : Int :=
  let u : Int := (2*l+p+1 : Nat)
  ((m : Int)-u)*((m : Int)+u)

def scaledCoefficient (m p : Nat) : Nat → Int
  | 0 => if p = 0 then 1 else m
  | l+1 => scaledCoefficient m p l * stepNumerator m p l

theorem numerator_is_difference_of_squares (a b : Int) :
    (a-b)*(a+b) = a*a-b*b := by
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm b a]
  omega

theorem parity_step_nonzero (q p l : Nat) :
    stepNumerator (2*q+p) p l ≠ 0 := by
  unfold stepNumerator
  apply Int.mul_ne_zero
  · omega
  · omega

/-- The selected-parity coefficient never vanishes, at ANY radial order.
The signed numerator absorbs the powers of i; no floating-point computation
or finite zero test is assumed. -/
theorem matched_coefficient_nonzero (q p l : Nat) :
    scaledCoefficient (2*q+p) p l ≠ 0 := by
  induction l with
  | zero =>
      by_cases h : p = 0
      · simp [scaledCoefficient, h]
      · simp only [scaledCoefficient, if_neg h]
        omega
  | succ l ih =>
      exact Int.mul_ne_zero ih (parity_step_nonzero q p l)

theorem denominator_factor_at_most_three (k p : Nat)
    (hk : 1 ≤ k) (hp : p ≤ 1) : 2*k+p ≤ 3*k := by omega

/-- There are only two
possible signed coordinates with a given absolute distance from \(m\). -/
theorem matched_distance_two_fibres (m a b d : Int)
    (ha : a-m = d ∨ a-m = -d)
    (hb : b-m = d ∨ b-m = -d) : a = b ∨ a+b = 2*m := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

def ramp (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ramp r n + r^n

/-- Exact finite geometric tail after cancellation, in a denominator-free form. -/
theorem tail_telescopes (r n : Nat) :
    r * ramp r n + 1 = ramp r n + r^n := by
  induction n with
  | zero => simp [ramp]
  | succ n ih =>
      simp only [ramp, Nat.pow_succ, Nat.mul_add, Nat.mul_comm r (r^n)]
      omega

#print axioms matched_coefficient_nonzero
#print axioms denominator_factor_at_most_three
#print axioms numerator_is_difference_of_squares
#print axioms matched_distance_two_fibres
#print axioms tail_telescopes

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

/-- Product of n absolute values in the progression a,a+2,a+4,... . -/
def distances (a : Int) : Nat → Nat
  | 0 => 1
  | n+1 => a.natAbs * distances (a+2) n

theorem distances_last (a : Int) (n : Nat) :
    distances a (n+1) = distances a n * (a+2*(n:Int)).natAbs := by
  induction n generalizing a with
  | zero => simp [distances]
  | succ n ih =>
      rw [distances, ih (a+2), distances]
      have h : (a+2)+2*(n:Int) = a+2*((n+1:Nat):Int) := by omega
      rw [h, Nat.mul_assoc]

theorem distance_factorial_bound (n : Nat) (a b : Int) (hodd : a = 2*b+1) :
    fact n ≤ 2^n * distances a n := by
  induction n generalizing a b with
  | zero => simp [fact, distances]
  | succ n ih =>
      have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr (by omega)
      have lo := Int.le_natAbs (a := -a)
      rw [Int.natAbs_neg] at lo
      have hi := Int.le_natAbs (a := a+2*(n:Int))
      have h : n+1 ≤ 2*a.natAbs ∨
          n+1 ≤ 2*(a+2*(n:Int)).natAbs := by omega
      rcases h with h | h
      · have ho : a+2 = 2*(b+1)+1 := by omega
        have step := Nat.mul_le_mul (ih (a+2) (b+1) ho) h
        calc
          fact (n+1) = fact n * (n+1) := rfl
          _ ≤ (2^n * distances (a+2) n) * (2*a.natAbs) := step
          _ = 2^(n+1) * distances a (n+1) := by
            simp only [Nat.pow_succ, distances]
            ac_rfl
      · have step := Nat.mul_le_mul (ih a b hodd) h
        calc
          fact (n+1) = fact n * (n+1) := rfl
          _ ≤ (2^n * distances a n) * (2*(a+2*(n:Int)).natAbs) := step
          _ = 2^(n+1) * distances a (n+1) := by
            rw [Nat.pow_succ, distances_last]
            ac_rfl

def commonDenominator (p : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => commonDenominator p n * (2*n+p+1)

def fullDenominator (p : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => fullDenominator p n * ((2*n+p+1)*(2*n+p+2))

theorem full_denominator_bound (p n : Nat) (hp : p ≤ 1) :
    fullDenominator p n ≤ commonDenominator p n * (3^n * fact n) := by
  induction n with
  | zero => simp [fullDenominator, commonDenominator, fact]
  | succ n ih =>
      have hs : 2*n+p+2 ≤ 3*(n+1) := by omega
      calc
        fullDenominator p (n+1)
            = fullDenominator p n * ((2*n+p+1)*(2*n+p+2)) := rfl
        _ ≤ (commonDenominator p n * (3^n * fact n)) *
              ((2*n+p+1)*(3*(n+1))) :=
            Nat.mul_le_mul ih (Nat.mul_le_mul_left _ hs)
        _ = commonDenominator p (n+1) * (3^(n+1) * fact (n+1)) := by
            simp only [commonDenominator, Nat.pow_succ, fact]
            ac_rfl

theorem coefficient_product_lower (q p n : Nat) :
    commonDenominator p n * distances (1-2*(q:Int)) n ≤
    (scaledCoefficient (2*q+p) p n).natAbs := by
  induction n with
  | zero =>
      simp only [commonDenominator, distances, Nat.mul_one, scaledCoefficient]
      split
      · decide
      · rename_i h
        simp only [Int.natAbs_ofNat]
        omega
  | succ n ih =>
      let m : Int := ((2*q+p : Nat) : Int)
      let u : Int := ((2*n+p+1 : Nat) : Int)
      let d : Int := 1-2*(q:Int)+2*(n:Int)
      have hm : m-u = -d := by dsimp [m,u,d]; omega
      have hplus : (2*n+p+1) ≤ (m+u).natAbs := by
        have hh := Int.le_natAbs (a := m+u)
        dsimp [m,u] at hh
        omega
      have hs : (2*n+p+1)*d.natAbs ≤ (stepNumerator (2*q+p) p n).natAbs := by
        change (2*n+p+1)*d.natAbs ≤ ((m-u)*(m+u)).natAbs
        rw [Int.natAbs_mul, hm, Int.natAbs_neg,
          Nat.mul_comm d.natAbs (m+u).natAbs]
        exact Nat.mul_le_mul_right _ hplus
      calc
        commonDenominator p (n+1) * distances (1-2*(q:Int)) (n+1)
            = (commonDenominator p n * distances (1-2*(q:Int)) n) *
                ((2*n+p+1)*d.natAbs) := by
              rw [distances_last, commonDenominator]
              dsimp [d]
              ac_rfl
        _ ≤ (scaledCoefficient (2*q+p) p n).natAbs *
            (stepNumerator (2*q+p) p n).natAbs := Nat.mul_le_mul ih hs
        _ = (scaledCoefficient (2*q+p) p (n+1)).natAbs := by
            rw [scaledCoefficient, Int.natAbs_mul]

/-- The selected normalized coefficient is at least 6^(-n) in absolute
value, expressed without division. This is for all modes and all n. -/
theorem matched_coefficient_exp_lower (q p n : Nat) (hp : p ≤ 1) :
    fullDenominator p n ≤ 6^n * (scaledCoefficient (2*q+p) p n).natAbs := by
  have hd := distance_factorial_bound n (1-2*(q:Int)) (-(q:Int)) (by omega)
  calc
    fullDenominator p n ≤ commonDenominator p n * (3^n * fact n) :=
      full_denominator_bound p n hp
    _ ≤ commonDenominator p n * (3^n * (2^n * distances (1-2*(q:Int)) n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = 6^n * (commonDenominator p n * distances (1-2*(q:Int)) n) := by
      have hpow : (6:Nat)^n = 3^n * 2^n := by rw [← Nat.mul_pow]
      rw [hpow]
      ac_rfl
    _ ≤ 6^n * (scaledCoefficient (2*q+p) p n).natAbs :=
      Nat.mul_le_mul_left _ (coefficient_product_lower q p n)

#print axioms matched_coefficient_exp_lower
#print axioms distance_factorial_bound

end ProofBridge.Pocket
