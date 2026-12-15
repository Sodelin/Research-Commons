import MasonGaussLeading1505
set_option autoImplicit false
namespace CoefficientPole.StockGaussModulus
open StockGaussLeading (Multiple)
open StockPolynomialContent (egcd euclid_exact signedWeight signed_exact)
open PairArithmetic SignedOrderCore

structure PrimeFactor (m : Nat) where
  d : Nat
  above : 1<d
  divides : d∣m
  least : ∀ n,1<n → n<d → ¬ n∣m

inductive Sweep (m n : Nat) : Type where
  | empty (e : ∀ d,d≤n → 1<d → ¬ d∣m) : Sweep m n
  | hit (p : PrimeFactor m) (ceiling : p.d≤n) : Sweep m n

/-- Incrementally checks every index through the first divisor strictly
    greater than one. It produces that divisor with all prior exclusions. -/
def scan (m : Nat) : (bound : Nat) → Sweep m bound
  | 0 => .empty (fun d hi lo=>False.elim ((Nat.not_lt_zero _) (Nat.lt_of_lt_of_le lo hi)))
  | n+1 =>
    match scan m n with
    | .hit p below => .hit p (Nat.le_trans below (Nat.le_succ _))
    | .empty prev =>
      if l : 1<n+1 then
        if v : n+1 ∣ m then
          .hit ⟨n+1,l,v,fun d a b=>prev d (Nat.le_of_lt_succ b) a⟩ (Nat.le_refl _)
        else
          .empty (fun d hi lo=> by
            cases Nat.lt_or_eq_of_le hi with
            | inl z => exact prev d (Nat.le_of_lt_succ z) lo
            | inr z => exact z ▸ v)
      else
        .empty (fun d hi lo=>False.elim (l (Nat.lt_of_lt_of_le lo hi)))

def least (m : Nat) (pos : 1<m) : PrimeFactor m :=
  match scan m m with
  | .empty E => False.elim (E m (Nat.le_refl _) pos (Nat.dvd_refl _))
  | .hit H _ => H

theorem prime_divisors {m : Nat} (p : PrimeFactor m) {d : Nat} (D : d∣p.d) :
    d=1 ∨ d=p.d := by
  have pp := Nat.lt_trans (Nat.zero_lt_succ 0) p.above
  have h := Nat.le_of_dvd pp D
  cases Nat.lt_or_eq_of_le h with
  | inr eq => exact .inr eq
  | inl lt =>
    apply Or.inl
    have b : ¬1<d := fun dl=>p.least d dl lt (Nat.dvd_trans D p.divides)
    have dp : 0<d := by
      apply Nat.pos_of_ne_zero
      intro Z
      obtain ⟨k,H⟩ := D
      rw [Z,Nat.zero_mul] at H
      exact Nat.ne_of_gt pp H
    exact Nat.le_antisymm (Nat.le_of_not_lt b) dp

theorem zeroProduct {m : Nat} (p : PrimeFactor m) (a b : Int) :
    Multiple (Int.ofNat p.d) (a*b) →
      Multiple (Int.ofNat p.d) a ∨ Multiple (Int.ofNat p.d) b := by
  intro ⟨v,V⟩
  by_cases D : p.d∣a.natAbs
  · exact .inl ((Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr D) : Int.ofNat p.d∣a))
  · apply Or.inr
    have c : Nat.gcd p.d a.natAbs=1 := by
      cases prime_divisors p (Nat.gcd_dvd_left p.d a.natAbs) with
      | inl h => exact h
      | inr h => exact False.elim (D (h ▸ Nat.gcd_dvd_right p.d a.natAbs))
    let R := egcd p.d a.natAbs
    let w := signedWeight a R.2
    have E := euclid_exact p.d p.d a.natAbs (Nat.le_refl _)
    change R.1*Int.ofNat p.d + R.2*Int.ofNat a.natAbs=Int.ofNat (Nat.gcd p.d a.natAbs) at E
    rw [c,←signed_exact] at E
    have eq : (R.1*Int.ofNat p.d+w*a)*b=Int.ofNat p.d*(R.1*b+w*v) := by
      rw [distributeLeft,timesComm R.1 (Int.ofNat p.d),slide (Int.ofNat p.d),slide w,
        V,switch w (Int.ofNat p.d),←distribute]
    change R.1*Int.ofNat p.d+w*a=1 at E
    rw [E,Int.one_mul] at eq
    exact ⟨_,eq⟩

theorem fixture : (least 77 (by decide)).d=7 := by rfl

#print axioms least
#print axioms prime_divisors
#print axioms zeroProduct
#print axioms fixture
end CoefficientPole.StockGaussModulus
