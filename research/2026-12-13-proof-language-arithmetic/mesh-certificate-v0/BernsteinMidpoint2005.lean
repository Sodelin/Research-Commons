import FastGuard1950
set_option autoImplicit false
namespace CoefficientPole.BernsteinMidpoint2005

abbrev Controls := Int × Int × Int
def p (c : Controls) (u v : Int) : Int :=
  c.1*u*u + (c.2.1*v*u + c.2.1*v*u) + c.2.2*v*v

def left (c : Controls) : Controls :=
  (c.1+c.1+c.1+c.1, c.1+c.2.1+c.1+c.2.1, c.1+c.2.1+c.2.1+c.2.2)

def right (c : Controls) : Controls :=
  (c.1+c.2.1+c.2.1+c.2.2, c.2.1+c.2.2+c.2.1+c.2.2, c.2.2+c.2.2+c.2.2+c.2.2)

/- Coordinates are complementary numerators. The midpoint children
   use four times the original coefficient stock. -/
theorem left_eval (c : Controls) (u v : Int) :
    p (left c) u v = p c (u+u+v) v := by
  simp only [p,left,Int.add_mul,Int.mul_add]
  ac_rfl

theorem right_eval (c : Controls) (u v : Int) :
    p (right c) u v = p c u (u+v+v) := by
  simp only [p,right,Int.add_mul,Int.mul_add]
  ac_rfl

theorem lower (c : Controls) {m u v : Int} (U : 0≤u) (V : 0≤v)
    (A : m≤c.1) (B : m≤c.2.1) (C : m≤c.2.2) :
    m*(u+v)*(u+v) ≤ p c u v := by
  have P := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right A U) U
  have Q := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right B V) U
  have R := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right C V) V
  have I : m*u*(u+v)+m*v*(u+v) =
      m*u*u + (m*v*u+m*v*u) + m*v*v := by
    simp only [Int.mul_add]
    ac_rfl
  rw [Int.mul_add m u v, Int.add_mul, I]
  unfold p
  omega

def check (m : Int) (c : Controls) : Bool := decide (m≤c.1 ∧ m≤c.2.1 ∧ m≤c.2.2)
def splitCheck (m : Int) (c : Controls) : Bool := check m (left c) && check m (right c)

theorem split_sound (c : Controls) {m u v : Int} (U : 0≤u) (V : 0≤v)
    (H : splitCheck m c=true) :
    m*(u+v)*(u+v) ≤ p c (u+u+v) v ∧
    m*(u+v)*(u+v) ≤ p c u (u+v+v) := by
  simp only [splitCheck,check,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨l,r⟩ := H
  exact ⟨left_eval c u v ▸ lower (left c) U V l.1 l.2.1 l.2.2,
    right_eval c u v ▸ lower (right c) U V r.1 r.2.1 r.2.2⟩

theorem whole (c : Controls) {m u v : Int} (U : 0≤u) (V : 0≤v)
    (H : splitCheck (4*m) c=true) : m*(u+v)*(u+v) ≤ p c u v := by
  have E : (4*m)*(u+v)*(u+v)=4*(m*(u+v)*(u+v)) := by simp only [Int.mul_assoc]
  have D : p c (u+u) (v+v) =
      p c u v + p c u v + p c u v + p c u v := by
    simp only [p,Int.add_mul,Int.mul_add]
    ac_rfl
  by_cases h : v≤u
  · have S := (split_sound c (u:=u-v) (v:=v+v) (by omega) (by omega) H).1
    rw [show u-v+(v+v)=u+v by omega,show u-v+(u-v)+(v+v)=u+u by omega,D,E] at S
    omega
  · have S := (split_sound c (u:=u+u) (v:=v-u) (by omega) (by omega) H).2
    rw [show u+u+(v-u)=u+v by omega,show u+v+(v-u)=v+v by omega,D,E] at S
    omega

def near : Controls := (262145, -262143, 262145)
example : left near = (1048580,4,4) := by decide
example : right near = (4,4,1048580) := by decide
example : check 1 near = false := by decide
example : splitCheck 4 near = true := by decide

#eval splitCheck 4 near
#print axioms split_sound
#print axioms whole
end CoefficientPole.BernsteinMidpoint2005
