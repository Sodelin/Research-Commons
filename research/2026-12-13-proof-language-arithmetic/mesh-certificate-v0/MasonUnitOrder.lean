import MasonIntegerConvolution
set_option autoImplicit false
namespace CoefficientPole.IntegerVanishing
open IntegerHost (rules)

def headLive (q : Series Int) : Prop := q 0≠0

private theorem natLive {n : Nat} (h : 0<n) : Int.ofNat n≠0 := by
  intro w
  have e := Int.ofNat.inj w
  exact Nat.not_lt_zero 0 (e ▸ h)

private theorem negLive {n : Nat} (h : 0<n) : Int.negOfNat n≠0 := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n => intro e; cases e

theorem product_nonzero {a b : Int} (ha : a≠0) (hb : b≠0) : a*b≠0 := by
  cases a with
  | ofNat a =>
    have ap : 0<a := Nat.pos_of_ne_zero (fun e=>ha (congrArg Int.ofNat e))
    cases b with
    | ofNat b =>
      have bp : 0<b := Nat.pos_of_ne_zero (fun e=>hb (congrArg Int.ofNat e))
      exact natLive (Nat.mul_pos ap bp)
    | negSucc b => exact negLive (Nat.mul_pos ap (Nat.zero_lt_succ b))
  | negSucc a =>
    cases b with
    | ofNat b =>
      have bp : 0<b := Nat.pos_of_ne_zero (fun e=>hb (congrArg Int.ofNat e))
      exact negLive (Nat.mul_pos (Nat.zero_lt_succ a) bp)
    | negSucc b => exact natLive (Nat.mul_pos (Nat.zero_lt_succ a) (Nat.zero_lt_succ b))

theorem nonzero_factor {x y : Int} (hy : y≠0) : x*y=0 ↔ x=0 := by
  constructor
  · intro h
    by_cases h₀ : x=0
    · exact h₀
    · exact False.elim (product_nonzero h₀ hy h)
  · intro h
    rw [h,PairArithmetic.zeroTimes]

theorem coefficient_at (p q : Series Int) (n : Nat) (h : Vanish rules p n) :
    mul rules p q n=p n*q 0 := by
  have z : Vanish rules q 0 := fun k e=>False.elim (Nat.not_lt_zero k e)
  have b := (leading h z).2
  rw [Nat.add_zero] at b
  exact b

theorem reflect_vanish (p q : Series Int) (hq : headLive q) (n : Nat)
    (h : Vanish rules (mul rules p q) n) : Vanish rules p n := by
  induction n with
  | zero => intro k e; exact False.elim (Nat.not_lt_zero k e)
  | succ n ih =>
    have hp := ih (fun k e=>h k (Nat.lt_trans e (Nat.lt_succ_self n)))
    have z : mul rules p q n=0 := h n (Nat.lt_succ_self n)
    have c : p n=0 := (nonzero_factor hq).mp ((coefficient_at p q n hp).symm.trans z)
    intro k w
    by_cases h₀ : k<n
    · exact hp k h₀
    · have e : k=n := Nat.le_antisymm (Nat.le_of_lt_succ w) (Nat.le_of_not_lt h₀)
      exact e.symm ▸ c

theorem vanish_iff (p q : Series Int) (hq : headLive q) (n : Nat) :
    Vanish rules (mul rules p q) n ↔ Vanish rules p n :=
  ⟨reflect_vanish p q hq n,fun h=>zeroL h q⟩

def ExactOrder (p : Series Int) (n : Nat) : Prop := Vanish rules p n ∧ p n≠0

theorem exact_order_iff (p q : Series Int) (hq : headLive q) (n : Nat) :
    ExactOrder (mul rules p q) n ↔ ExactOrder p n := by
  constructor
  · intro z
    have h := (vanish_iff p q hq n).mp z.1
    exact ⟨h,fun e=>z.2 ((coefficient_at p q n h).trans ((nonzero_factor hq).mpr e))⟩
  · intro z
    refine ⟨(vanish_iff p q hq n).mpr z.1,?_⟩
    intro e
    exact product_nonzero z.2 hq ((coefficient_at p q n z.1).symm.trans e)

theorem exact_order_iff_left (p q : Series Int) (hp : headLive p) (n : Nat) :
    ExactOrder (mul rules p q) n ↔ ExactOrder q n := by
  have e : ExactOrder (mul rules p q) n ↔ ExactOrder (mul rules q p) n := by
    have z := IntegerConvolution.commutative p q
    exact ⟨fun h=>⟨fun k l=>(z k).symm.trans (h.1 k l),
      fun hn=>h.2 ((z n).trans hn)⟩,
      fun h=>⟨fun k l=>(z k).trans (h.1 k l),
        fun hn=>h.2 ((z n).symm.trans hn)⟩⟩
  exact e.trans (exact_order_iff q p hp n)

#print axioms product_nonzero
#print axioms coefficient_at
#print axioms vanish_iff
#print axioms exact_order_iff
#print axioms exact_order_iff_left
end CoefficientPole.IntegerVanishing

