import MasonPolynomialContentTerms1450
set_option autoImplicit false
namespace CoefficientPole.StockGaussLeading
open IntegerHost (rules)
open ListDegree (coefficients)
open IntegerRowArithmetic (product product_coeff)
open PairArithmetic SignedOrderCore

def Multiple (m x : Int) : Prop := ∃ a : Int,x=m*a

private theorem timesR {m z : Int} (A : Multiple m z) (v : Int) : Multiple m (z*v) := by
  obtain ⟨a,E⟩ := A
  exact ⟨a*v,E ▸ slide m a v⟩

private theorem plusClosed {m a b : Int} (A : Multiple m a) (B : Multiple m b) :
    Multiple m (a+b) := by
  obtain ⟨u,E⟩ := A
  obtain ⟨v,F⟩ := B
  exact ⟨u+v,(congrArg (·+b) E).trans ((congrArg (m*u+·) F).trans (distribute m u v).symm)⟩

private theorem tail_vanish (m : Int) (p q : Series Int) (n : Nat)
    (Q : ∀ i,i≤n → Multiple m (q i)) :
    Multiple m (mul rules p q n) := by
  induction n generalizing p with
  | zero =>
    change Multiple m (p 0*q 0)
    rw [timesComm]
    exact timesR (Q 0 (Nat.le_refl _)) _
  | succ n ih =>
    change Multiple m (p 0*q (n+1)+mul rules (tail p) q n)
    apply plusClosed
    · rw [timesComm]
      exact timesR (Q (n+1) (Nat.le_refl _)) _
    · exact ih (tail p) (fun j h=>Q j (Nat.le_trans h (Nat.le_succ _)))

theorem first_active (m : Int) (p q : Series Int) (i j : Nat)
    (P : ∀ t,t<i → Multiple m (p t)) (Q : ∀ t,t<j → Multiple m (q t)) :
    ∃ k : Int,mul rules p q (i+j)=p i*q j+m*k := by
  induction i generalizing p with
  | zero =>
    rw [Nat.zero_add]
    cases j with
    | zero => exact ⟨0,by change p 0*q 0=p 0*q 0+m*0; rw [Int.mul_zero,Int.add_zero]⟩
    | succ j =>
      obtain ⟨k,K⟩ := tail_vanish m (tail p) q j (fun t l=>Q t (Nat.lt_succ_of_le l))
      exact ⟨k,congrArg (p 0*q (j+1)+·) K⟩
  | succ i ih =>
    obtain ⟨u,U⟩ := timesR (P 0 (Nat.zero_lt_succ i)) (q (i+j+1))
    obtain ⟨v,V⟩ := ih (tail p) (fun t l=>P (t+1) (Nat.succ_lt_succ l))
    refine ⟨u+v,?_⟩
    rw [Nat.succ_add]
    change p 0*q (i+j+1)+mul rules (tail p) q (i+j)=p (i+1)*q j+m*(u+v)
    rw [U,V,←asc,comm (m*u) (tail p i*q j),asc,←distribute]
    rfl

theorem first_active_rows (m : Int) (p q : List Int) (i j : Nat)
    (P : ∀ t,t<i → Multiple m (coefficients p t)) (Q : ∀ t,t<j → Multiple m (coefficients q t)) :
    ∃ k : Int,coefficients (product p q) (i+j)=coefficients p i*coefficients q j+m*k := by
  rw [product_coeff]
  exact first_active m _ _ i j P Q

/-- A single field-like modulus and least active inputs suffice to prove
    the output has an active coefficient. There is no prime factor roster. -/
theorem outputs_active (m : Int) (p q : List Int) (i j : Nat)
    (P : ∀ t,t<i → Multiple m (coefficients p t)) (Q : ∀ t,t<j → Multiple m (coefficients q t))
    (pi : ¬Multiple m (coefficients p i)) (qj : ¬Multiple m (coefficients q j))
    (E : ∀ a b,Multiple m (a*b) → Multiple m a ∨ Multiple m b) :
    ¬Multiple m (coefficients (product p q) (i+j)) := by
  intro ⟨v,V⟩
  obtain ⟨u,U⟩ := first_active_rows m p q i j P Q
  have C : Multiple m (coefficients p i*coefficients q j) := by
    refine ⟨v+-u,?_⟩
    rw [distribute,timesNeg]
    have c := congrArg (·+ -(m*u)) (U.symm.trans V)
    change (coefficients p i*coefficients q j+m*u)+ -(m*u)=m*v+ -(m*u) at c
    rw [asc,inverse,Int.add_zero] at c
    exact c
  cases E _ _ C with
  | inl h => exact pi h
  | inr h => exact qj h

#print axioms first_active_rows
#print axioms outputs_active
end CoefficientPole.StockGaussLeading
