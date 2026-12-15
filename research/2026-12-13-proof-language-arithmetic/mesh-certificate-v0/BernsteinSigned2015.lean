import BernsteinRecursive2010
set_option autoImplicit false
namespace CoefficientPole.BernsteinSigned2015
open CoefficientPole.BernsteinMidpoint2005
open CoefficientPole.BernsteinRecursive2010 (run sound)

def neg (c : Controls) : Controls := (-c.1,-c.2.1,-c.2.2)

theorem neg_eval (c : Controls) (u v : Int) : p (neg c) u v = -(p c u v) := by
  simp only [p,neg,Int.neg_mul]
  omega

def bounds (lo hi : Int) (c : Controls) (n : Nat) : Bool :=
  run lo c n && run (-hi) (neg c) n

theorem bounds_sound {lo hi : Int} {c : Controls} {n : Nat} (H : bounds lo hi c n=true)
    {u v : Int} (U : 0≤u) (V : 0≤v) :
    lo*(u+v)*(u+v) ≤ p c u v ∧ p c u v ≤ hi*(u+v)*(u+v) := by
  simp only [bounds,Bool.and_eq_true] at H
  have Q := sound n H.2 u v U V
  rw [neg_eval] at Q
  simp only [Int.neg_mul] at Q
  exact ⟨sound n H.1 u v U V, by omega⟩

inductive Sign where
  | positive | negative | unclassified
  deriving DecidableEq, Repr

/-- Failure to certify either sign is not evidence of a zero. -/
def sign (m : Int) (c : Controls) (n : Nat) : Sign :=
  if run m c n then .positive
  else if run m (neg c) n then .negative
  else .unclassified

def SignCertificate (m : Int) (c : Controls) (s : Sign) : Prop :=
  ∀ u v : Int, 0≤u → 0≤v →
     match s with
     | .positive => m*(u+v)*(u+v) ≤ p c u v
     | .negative => p c u v ≤ -(m*(u+v)*(u+v))
     | .unclassified => True

theorem sign_sound (m : Int) (c : Controls) (n : Nat) :
    SignCertificate m c (sign m c n) := by
  unfold sign
  split
  · next H =>
      exact sound n (show run m c n=true from H)
  · split
    · next H =>
        intro u v U V
        have Q := sound n (show run m (neg c) n=true from H) u v U V
        rw [neg_eval] at Q
        change p c u v ≤ -(m*(u+v)*(u+v))
        omega
    · intro _ _ _ _
      exact True.intro

/-- In particular, the same positive reserve cannot certify both signs. -/
theorem exclusive {m : Int} {c : Controls} {i j : Nat} (M : 0<m)
    (P : run m c i=true) (N : run m (neg c) j=true) : False := by
  have L := sound i P 1 0 (by decide) (by decide)
  have R := sound j N 1 0 (by decide) (by decide)
  rw [neg_eval] at R
  simp only [Int.add_zero,Int.mul_one] at L R
  omega

open CoefficientPole.BernsteinRecursive2010 (offCenter)
example : sign 1 (neg offCenter) 1 = .unclassified := by decide
example : sign 1 (neg offCenter) 2 = .negative := by decide
example : bounds (-589825) (-1) (neg offCenter) 2 = true := by decide
#eval (sign 1 (neg offCenter) 1, sign 1 (neg offCenter) 2, bounds (-589825) (-1) (neg offCenter) 2)
#print axioms bounds_sound
#print axioms sign_sound
#print axioms exclusive
end CoefficientPole.BernsteinSigned2015
