import Lean

namespace NoncentralTelescoping

def fan (x y : Int) : Nat → Int
  | 0 => 1
  | n+1 => x * fan x y n + y^(n+1)

theorem fan_difference (x y : Int) (n : Nat) :
    (x-y) * fan x y n = x^(n+1) - y^(n+1) := by
  induction n with
  | zero => simp [fan, Int.pow_succ]
  | succ n ih =>
    rw [fan, Int.mul_add]
    calc
      (x-y) * (x * fan x y n) + (x-y) * y^(n+1)
        = x * ((x-y) * fan x y n) + (x-y) * y^(n+1) := by ac_rfl
      _ = x * (x^(n+1)-y^(n+1)) + (x-y)*y^(n+1) := by rw [ih]
      _ = x^(n+1+1)-y^(n+1+1) := by
        rw [Int.mul_sub, Int.sub_mul]
        have hx : x^(n+1+1) = x * x^(n+1) := by
          rw [Int.pow_succ, Int.mul_comm]
        have hy : y^(n+1+1) = y * y^(n+1) := by
          rw [Int.pow_succ, Int.mul_comm]
        rw [hx,hy]
        omega

def edge (a b c d : Int) : Int := a*d - b*c

theorem edge_weight (a b c d e f L : Int)
    (he : a+c+e=L) (ho : b+d+f=L) :
    edge a b e f - edge c d a b = L*(a-b) := by
  have h1 : f+d+b=L := by omega
  have h2 : e+c+a=L := by omega
  have h3 : a*b=b*a := Int.mul_comm _ _
  have h4 : d*a=a*d := Int.mul_comm _ _
  have h5 : c*b=b*c := Int.mul_comm _ _
  calc
    edge a b e f - edge c d a b
        = (a*f+a*d+a*b)-(b*e+b*c+b*a) := by
          unfold edge
          omega
    _ = a*(f+d+b)-b*(e+c+a) := by simp only [Int.mul_add]
    _ = L*(a-b) := by
          rw [h1,h2,Int.mul_sub,Int.mul_comm a L,Int.mul_comm b L]

def gain (a b c d e f : Int) (n : Nat) : Int :=
  (edge a b e f - edge c d a b) * fan a b n

theorem six_edge_cancellation (a b c d e f L : Int) (n : Nat)
    (he : a+c+e=L) (ho : b+d+f=L) :
    gain a b c d e f n + gain b c d e f a n +
    gain c d e f a b n + gain d e f a b c n +
    gain e f a b c d n + gain f a b c d e n = 0 := by
  unfold gain
  rw [edge_weight a b c d e f L he ho]
  rw [edge_weight b c d e f a L (by omega) (by omega)]
  rw [edge_weight c d e f a b L (by omega) (by omega)]
  rw [edge_weight d e f a b c L (by omega) (by omega)]
  rw [edge_weight e f a b c d L (by omega) (by omega)]
  rw [edge_weight f a b c d e L (by omega) (by omega)]
  simp only [Int.mul_assoc, fan_difference]
  simp only [Int.mul_sub]
  omega

#print axioms edge_weight
#print axioms six_edge_cancellation
end NoncentralTelescoping
