import BernsteinCubic2025
set_option autoImplicit false
namespace CoefficientPole.BernsteinCubicSigned
open CoefficientPole.BernsteinCubic2025 (Controls p triple run sound)

def neg (c : Controls) : Controls := (-c.1,-c.2.1,-c.2.2.1,-c.2.2.2)

theorem neg_eval (c : Controls) (u v : Int) : p (neg c) u v = -(p c u v) := by
  simp only [p,neg,triple,Int.neg_mul]
  omega

def Upper (h : Int) (c : Controls) : Prop :=
  ∀ u v : Int, 0≤u → 0≤v → p c u v ≤ h*(u+v)*(u+v)*(u+v)

theorem upper {h : Int} {c : Controls} (n : Nat) (H : run (-h) (neg c) n = true) :
    Upper h c := by
  intro u v U V
  have G := sound n H u v U V
  rw [neg_eval] at G
  simp only [Int.neg_mul] at G
  omega

def bounds (l h : Int) (c : Controls) (n : Nat) : Bool :=
  run l c n && run (-h) (neg c) n

theorem bounds_sound {l h : Int} {c : Controls} {n : Nat} (H : bounds l h c n = true) :
    BernsteinCubic2025.Margin l c ∧ Upper h c := by
  simp only [bounds,Bool.and_eq_true] at H
  exact ⟨sound n H.1, upper n H.2⟩

theorem exclusive {m : Int} {c : Controls} {i j : Nat} (M : 0<m)
    (P : run m c i=true) (N : run m (neg c) j=true) : False := by
  have A := sound i P 1 0 (by decide) (by decide)
  have B := upper (h:= -m) j (by simpa only [Int.neg_neg] using N) 1 0 (by decide) (by decide)
  simp only [Int.add_zero,Int.mul_one] at A B
  omega

def negativeOffCenter : Controls := neg BernsteinCubic2025.offCenter

theorem closeNegative : Upper (-3) negativeOffCenter :=
  upper 2 (by decide)

#eval (run 3 (neg negativeOffCenter) 1, run 3 (neg negativeOffCenter) 2)
#eval bounds 0 0 (0,0,0,0) 0
#print axioms neg_eval
#print axioms upper
#print axioms bounds_sound
#print axioms exclusive
#print axioms closeNegative
end CoefficientPole.BernsteinCubicSigned
