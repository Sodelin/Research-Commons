import SignedOrderCore
set_option autoImplicit false
namespace PoleObstruction
open SignedOrderCore PairArithmetic

-- Local coefficient streams in the coordinate t centered at the pole.
-- Neither a global expansion of the quotient nor support bounds are used.
abbrev Series := Nat → Int
def tail (p : Series) : Series := fun i => p (i+1)

-- Coefficient at degree n of the ordinary Cauchy product.
def mul (p q : Series) : Nat → Int
  | 0 => p 0*q 0
  | n+1 => p 0*q (n+1)+mul (tail p) q n

def euler (p : Series) : Series := fun n => Int.ofNat n*p n

def Vanish (p : Series) (n : Nat) := ∀ i, i<n → p i=0

variable {p q r : Series} {i j k n m : Nat}

theorem zeroL (v : Vanish p i) (q : Series) : Vanish (mul p q) i := by
  induction i generalizing p with
  | zero => exact fun k h => False.elim (Nat.not_lt_zero k h)
  | succ i ih =>
    have z := v 0 (Nat.zero_lt_succ i)
    have b : Vanish (tail p) i := fun k h => v _ (Nat.succ_lt_succ h)
    intro k h
    cases k with
    | zero => rw [mul,z,zeroTimes]
    | succ k =>
      rw [mul,z,zeroTimes,comm 0,Int.add_zero]
      exact ih b k (Nat.lt_of_succ_lt_succ h)

theorem zeroR (v : Vanish q j) (p : Series) : Vanish (mul p q) j := by
  intro k h
  induction k generalizing p with
  | zero => rw [mul,v 0 h,Int.mul_zero]
  | succ k ih =>
    rw [mul,v _ h,Int.mul_zero,ih (tail p) (Nat.lt_trans (Nat.lt_succ_self _) h),Int.add_zero]

theorem leading (f : Vanish p i) (g : Vanish q j) :
    Vanish (mul p q) (i+j) ∧ mul p q (i+j)=p i*q j := by
  induction i generalizing p with
  | zero =>
    rw [Nat.zero_add]
    refine ⟨zeroR g _,?_⟩
    cases j with
    | zero => rfl
    | succ j => rw [mul,zeroR g (tail p) j (Nat.lt_succ_self _),Int.add_zero]
  | succ i ih =>
    have z := f 0 (Nat.zero_lt_succ i)
    have b : Vanish (tail p) i := fun k h => f _ (Nat.succ_lt_succ h)
    obtain ⟨v,h⟩ := ih b
    rw [Nat.succ_add]
    constructor
    · intro k s
      cases k with
      | zero => rw [mul,z,zeroTimes]
      | succ k =>
        rw [mul,z,zeroTimes,comm 0,Int.add_zero]
        exact v k (Nat.lt_of_succ_lt_succ s)
    rw [mul,z,zeroTimes,comm 0,Int.add_zero]
    exact h

theorem vanishE (f : Vanish p i) : Vanish (euler p) i := by
  intro k h
  rw [euler,f k h,Int.mul_zero]

-- Scan only the given prefix, returning n if there is no earlier term.
def first (p : Series) : Nat → Nat
  | 0 => 0
  | n+1 => if p 0=0 then first (tail p) n+1 else 0

theorem scan (p : Series) (n : Nat) :
    first p n ≤ n ∧ Vanish p (first p n) ∧ (first p n=n ∨ p (first p n)≠0) := by
  induction n generalizing p with
  | zero =>
    exact ⟨Nat.le_refl _,fun k h => False.elim (Nat.not_lt_zero k h),.inl rfl⟩
  | succ n ih =>
    rw [first]
    by_cases h : p 0=0
    · rw [if_pos h]
      obtain ⟨a,b,c⟩ := ih (tail p)
      refine ⟨Nat.succ_le_succ a,?_,c.imp (fun e => congrArg Nat.succ e) (fun e => e)⟩
      intro k t
      cases k with
      | zero => exact h
      | succ k => exact b k (Nat.lt_of_succ_lt_succ t)
    rw [if_neg h]
    exact ⟨Nat.zero_le _,fun k t => False.elim (Nat.not_lt_zero k t),.inr h⟩

#print axioms zeroL
#print axioms zeroR
#print axioms leading
#print axioms vanishE
#print axioms scan

private theorem cancel {x y z : Int} (p : x≠0) (h : y*x=z*x) : y=z := by
  have aux {t : Int} (a : 0<t) (b : y*t=z*t) : y=z := by
    rw [timesComm y,timesComm z] at b
    exact anti (unscale a (by rw [b];exact refl _)) (unscale a (by rw [b];exact refl _))
  by_cases u : 0<x
  · exact aux u h
  by_cases v : 0< -x
  · exact aux v (by rw [timesNeg,timesNeg,h])
  have g := negOrder (order v)
  rw [Int.neg_zero,Int.neg_neg] at g
  exact False.elim (p (anti (order u) g))

private theorem nz {x y : Int} (p : x≠0) (q : y≠0) : x*y≠0 :=
  fun e => p (cancel q (by rw [zeroTimes];exact e))

private theorem absorbed {x y : Int} (h : x=x+y) : y=0 := by
  have e := congrArg (fun z => z+ -x) h
  dsimp only at e
  rw [inverse,comm x y,asc,inverse,Int.add_zero] at e
  exact e.symm

-- E=t d/dt. A rational primitive P/Q for R/t must pass
-- E(P) Q = P E(Q) + Q² R coefficientwise after clearing denominators.
def Pass (p q r : Series) (k : Nat) :=
  mul (euler p) q k = mul p (euler q) k + mul (mul q q) r k

theorem lower (f : Vanish p i) (g : Vanish q j) (h : i≤j) (r : Series)
    (e : k<i+j) : Pass p q r k := by
  have b := Nat.lt_of_lt_of_le e (Nat.add_le_add_right h j)
  rw [Pass,(leading (vanishE f) g).1 k e,(leading f (vanishE g)).1 k e,
    zeroL (leading g g).1 r k b,Int.add_zero]

theorem mismatch (f : Vanish p i) (g : Vanish q j) (h : i≤j)
    (e : i=j ∨ p i≠0) (u : q j≠0) (w : r 0≠0) : ¬ Pass p q r (i+j) := by
  intro t
  rw [Pass,(leading (vanishE f) g).2,(leading f (vanishE g)).2,
    euler,euler,slide,switch (p i) (Int.ofNat j)] at t
  rcases Nat.eq_or_lt_of_le h with z|z
  · subst i
    have a := absorbed t
    have d := (leading (leading g g).1
      (show Vanish r 0 from fun k h => False.elim (Nat.not_lt_zero k h))).2
    rw [Nat.add_zero,(leading g g).2] at d
    exact nz (nz u u) w (d.symm.trans a)
  have j' := Nat.add_lt_add_right z j
  rw [zeroL (leading g g).1 r _ j',Int.add_zero] at t
  exact Nat.ne_of_lt z (Int.ofNat.inj (cancel (nz (e.resolve_left (Nat.ne_of_lt z)) u) t))

def witness (p q : Series) (n : Nat) := first p (first q n) + first q n

theorem certificate (p : Series) (u : q n ≠ 0) (w : r 0 ≠ 0) :
    witness p q n ≤ n+n ∧
    (∀ k, k<witness p q n → Pass p q r k) ∧
    ¬Pass p q r (witness p q n) := by
  obtain ⟨jn,g,b⟩ := scan q n
  obtain ⟨ij,f,e⟩ := scan p (first q n)
  have v : q (first q n)≠0 := b.elim (fun t => t.symm ▸ u) id
  exact ⟨Nat.add_le_add (Nat.le_trans ij jn) jn,
    fun k h => lower f g ij r h,mismatch f g ij e v w⟩

theorem obstruction (p : Series) (u : q n ≠ 0) (w : r 0 ≠ 0) :
    ¬ (∀ k, k≤n+n → Pass p q r k) :=
  fun g => (certificate p u w).2.2 (g _ (certificate p u w).1)

#print axioms lower
#print axioms mismatch
#print axioms certificate
#print axioms obstruction

def monomial (n : Nat) : Series := fun k => if k=n then 1 else 0
def unit : Series := monomial 0

theorem simple (p : Series) (u : q n≠0) :
    ¬ (∀ k, Pass p q unit k) :=
  fun h => obstruction p u (show unit 0≠0 by decide) (fun k _ => h k)

-- The cutoff 2n is uniformly sharp: P=Q=t^n, R=1.
theorem sharp (n : Nat) :
    monomial n n≠0 ∧
    (∀ k, k<n+n → Pass (monomial n) (monomial n) unit k) ∧
    ¬Pass (monomial n) (monomial n) unit (n+n) := by
  have v : Vanish (monomial n) n :=
    fun i h => if_neg (Nat.ne_of_lt h)
  have g : monomial n n≠0 := by rw [monomial,if_pos rfl];decide
  exact ⟨g,fun _ h => lower v v (Nat.le_refl _) unit h,
    mismatch v v (Nat.le_refl _) (.inl rfl) g (by decide)⟩

-- The test takes only the first n+1 input coefficients for the
-- mismatch index; the verifier evaluates actual products.
def check (p q r : Series) (n : Nat) : Bool :=
  let k := witness p q n
  decide (mul (euler p) q k ≠ mul p (euler q) k + mul (mul q q) r k)

theorem verified (p : Series) (u : q n ≠ 0) (w : r 0 ≠ 0) : check p q r n=true := by
  have aux (P : Prop) [d : Decidable P] (h : P) : decide P=true := by
    cases d with
    | isTrue _ => rfl
    | isFalse g => exact False.elim (g h)
  exact aux _ (certificate p u w).2.2

#eval (witness (monomial 2) (monomial 5) 5,check (monomial 2) (monomial 5) unit 5)
#eval (witness (monomial 5) (monomial 5) 5,check (monomial 5) (monomial 5) unit 5)
#print axioms simple
#print axioms sharp
#print axioms verified
end PoleObstruction
