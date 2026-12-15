import BernsteinRecursive2010
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace CoefficientPole.BernsteinCubic2025

abbrev Controls := Int × Int × Int × Int
def double (x : Int) := x+x
def triple (x : Int) := x+x+x
def four (x : Int) := double (double x)
def eight (x : Int) := double (four x)

def p (c : Controls) (u v : Int) : Int :=
  c.1*u*u*u + triple (c.2.1*u*u*v) + triple (c.2.2.1*u*v*v) + c.2.2.2*v*v*v

def center (c : Controls) : Int :=
  c.1 + triple c.2.1 + triple c.2.2.1 + c.2.2.2

def left (c : Controls) : Controls :=
  (eight c.1, four (c.1+c.2.1), double (c.1+double c.2.1+c.2.2.1), center c)

def right (c : Controls) : Controls :=
  (center c, double (c.2.1+double c.2.2.1+c.2.2.2), four (c.2.2.1+c.2.2.2), eight c.2.2.2)

theorem left_eval (c : Controls) (u v : Int) :
    p (left c) u v = p c (u+u+v) v := by
  simp only [p,left,center,eight,four,double,triple,Int.add_mul,Int.mul_add]
  ac_rfl

theorem right_eval (c : Controls) (u v : Int) :
    p (right c) u v = p c u (u+v+v) := by
  simp only [p,right,center,eight,four,double,triple,Int.add_mul,Int.mul_add]
  ac_rfl

theorem lower (c : Controls) {m u v : Int} (U : 0≤u) (V : 0≤v)
    (A : m≤c.1) (B : m≤c.2.1) (C : m≤c.2.2.1) (D : m≤c.2.2.2) :
    m*(u+v)*(u+v)*(u+v) ≤ p c u v := by
  have up {a b t : Int} (H : a≤b) (T : 0≤t) := Int.mul_le_mul_of_nonneg_right H T
  have W := up (up (up A U) U) U
  have X := up (up (up B U) U) V
  have Y := up (up (up C U) V) V
  have Z := up (up (up D V) V) V
  calc
    _ = p (m,m,m,m) u v := by
      simp only [p,triple,Int.mul_add,Int.add_mul]
      ac_rfl
    _ ≤ _ := by dsimp only [p,triple]; omega

def check (m : Int) (c : Controls) : Bool :=
  decide (m≤c.1 ∧ m≤c.2.1 ∧ m≤c.2.2.1 ∧ m≤c.2.2.2)

def run (m : Int) (c : Controls) : Nat → Bool
  | 0 => check m c
  | n+1 => check m c || (run (8*m) (left c) n && run (8*m) (right c) n)

def Margin (m : Int) (c : Controls) : Prop :=
    ∀ u v : Int, 0≤u → 0≤v → m*(u+v)*(u+v)*(u+v) ≤ p c u v

theorem checked (m : Int) (c : Controls) (H : check m c=true) : Margin m c := by
  simp only [check,decide_eq_true_eq] at H
  exact fun _ _ U V => BernsteinCubic2025.lower c U V H.1 H.2.1 H.2.2.1 H.2.2.2

theorem children (c : Controls) (m : Int)
    (L : Margin (8*m) (left c)) (R : Margin (8*m) (right c)) : Margin m c := by
  intro u v U V
  have E : (8*m)*(u+v)*(u+v)*(u+v)=8*(m*(u+v)*(u+v)*(u+v)) := by simp only [Int.mul_assoc]
  have Q (x : Int) : eight x = 8*x := by unfold eight four double; omega
  have D : p c (u+u) (v+v) = eight (p c u v) := by
    simp only [p,triple,eight,four,double,Int.mul_add,Int.add_mul]
    ac_rfl
  by_cases h : v≤u
  · have S := L (u-v) (v+v) (by omega) (by omega)
    rw [left_eval,show u-v+(v+v)=u+v by omega,
      show u-v+(u-v)+(v+v)=u+u by omega,D,Q,E] at S
    omega
  · have S := R (u+u) (v-u) (by omega) (by omega)
    rw [right_eval,show u+u+(v-u)=u+v by omega,show u+v+(v-u)=v+v by omega,D,Q,E] at S
    omega

theorem sound (n : Nat) {m : Int} {c : Controls} (H : run m c n=true) : Margin m c := by
  induction n generalizing m c with
  | zero => exact checked m c H
  | succ n ih =>
    simp only [run,Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with K | ⟨L,R⟩
    · exact checked m c K
    · exact children c m (ih L) (ih R)

def quadraticProduct (c : BernsteinMidpoint2005.Controls) : Controls :=
  (triple c.1, double (c.1+c.2.1), four c.2.1+c.2.2, double (triple c.2.2))

theorem product_eval (c : BernsteinMidpoint2005.Controls) (u v : Int) :
    p (quadraticProduct c) u v =
      (u+double v)*triple (BernsteinMidpoint2005.p c u v) := by
  simp only [p,BernsteinMidpoint2005.p,quadraticProduct,triple,double,four,Int.add_mul,Int.mul_add]
  ac_rfl

/-- Cubic controls for (1+x)((x-1/4)^2+2^-20), stock 3*2^20. -/
def offCenter : Controls := quadraticProduct BernsteinRecursive2010.offCenter
example : offCenter = (196611,-262140,-196603,3538950) := by decide

example : run 3 offCenter 1 = false := by decide
theorem offCenterMargin : Margin 3 offCenter := sound 2 (by decide)

#eval (run 3 offCenter 1, run 3 offCenter 2, run 3 offCenter 3)
#print axioms left_eval
#print axioms right_eval
#print axioms lower
#print axioms sound
#print axioms product_eval
end CoefficientPole.BernsteinCubic2025
